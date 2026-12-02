#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers_floating_point.hpp>

#include "libslic3r/BoundingBox.hpp"
#include "libslic3r/Model.hpp"
#include "libslic3r/Orient.hpp"
#include "libslic3r/Point.hpp"
#include "libslic3r/TriangleMesh.hpp"
#include "libslic3r/libslic3r.h"

#include <functional>
#include <string>
#include <utility>

using namespace Slic3r;
using Catch::Matchers::WithinAbs;

namespace {

// Height of the part once auto-orient has run on an object whose instance starts with the given rotation.
double oriented_height(TriangleMesh mesh, const Vec3d &start_rotation)
{
    Model        model;
    ModelObject *object = model.add_object();
    object->add_volume(std::move(mesh), ModelVolumeType::MODEL_PART, false);
    object->add_instance()->set_rotation(start_rotation);

    orientation::orient(object);

    return object->mesh().bounding_box().size().z();
}

// A smooth body with no flat face: an ellipsoid with the given semi-axes.
TriangleMesh make_ellipsoid(const Vec3f &radii = Vec3f(8.f, 5.f, 3.f))
{
    TriangleMesh mesh = make_sphere(1., 2. * PI / 90.);
    mesh.scale(radii);
    return mesh;
}

// Auto-orients the object's first instance the way the plater does with its default settings, on a printer
// with a fan on the side: the support-area parameters, then the rotation that lays the part down and the one
// that turns it towards the fan.
double orient_like_the_plater(ModelObject &object)
{
    orientation::OrientMesh item;
    item.name              = object.name;
    item.mesh              = object.mesh();
    item.overhang_angle    = 30;
    item.cooling_direction = Vec3d(1., 0., 0.);
    item.has_cooling_fan   = true;
    orientation::OrientMeshs items;
    items.emplace_back(std::move(item));

    orientation::OrientParams params;
    orientation::set_minimal_support_area_params(params);
    params.progressind   = [](unsigned, std::string) {};
    params.stopcondition = [] { return false; };
    orientation::orient(items, orientation::OrientMeshs{}, params);

    ModelInstance *instance = object.instances.front();
    instance->rotate(items.front().rotation_matrix);
    instance->rotate(items.front().rotation_matrix_vertical);
    object.invalidate_bounding_box();
    object.ensure_on_bed();
    return object.mesh().bounding_box().size().z();
}

} // namespace

TEST_CASE("Auto-orient of a body without flat faces does not depend on its starting rotation", "[Orient]")
{
    const Vec3d start = GENERATE(as<Vec3d>{}, Vec3d(0., 0., 0.), Vec3d(0.5, 0., 0.), Vec3d(0.3, 0.8, -0.5),
                                 Vec3d(1.9, 0.7, 2.4), Vec3d(1., -1.2, 0.4));
    // It ends up on its shortest axis, 6 mm high, whichever way it started.
    CHECK_THAT(oriented_height(make_ellipsoid(), start), WithinAbs(6., 0.05));
}

TEST_CASE("Auto-orient with the plater's settings gives the same pose when run again", "[Orient]")
{
    const auto [rx, ry, rz, ax, ay, az] = GENERATE(table<float, float, float, double, double, double>({
        { 8.f, 5.f, 3.f, 0.3, 0.8, -0.5 },
        { 9.f, 6.f, 4.f, 0.6, 0.6, 0.6 },
        { 8.f, 6.f, 3.f, 0.3, 0.8, -0.5 } }));

    Model        model;
    ModelObject *object = model.add_object();
    object->add_volume(make_ellipsoid(Vec3f(rx, ry, rz)), ModelVolumeType::MODEL_PART, false);
    object->add_instance()->set_rotation(Vec3d(ax, ay, az));

    const double first  = orient_like_the_plater(*object);
    const double second = orient_like_the_plater(*object);
    CHECK_THAT(second, WithinAbs(first, 0.05));
}

TEST_CASE("Auto-orient lays a part with flat faces on its largest face from any starting rotation", "[Orient]")
{
    const Vec3d start = GENERATE(as<Vec3d>{}, Vec3d(0., 0., 0.), Vec3d(0.5, 0., 0.), Vec3d(0.3, 0.8, -0.5),
                                 Vec3d(1.9, 0.7, 2.4));
    SECTION("box") {
        CHECK_THAT(oriented_height(make_cube(30., 20., 8.), start), WithinAbs(8., 0.01));
    }
    SECTION("disc") {
        CHECK_THAT(oriented_height(make_cylinder(10., 6.), start), WithinAbs(6., 0.01));
    }
}
