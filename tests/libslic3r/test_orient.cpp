#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/matchers/catch_matchers_floating_point.hpp>

#include "libslic3r/BoundingBox.hpp"
#include "libslic3r/Model.hpp"
#include "libslic3r/Orient.hpp"
#include "libslic3r/Point.hpp"
#include "libslic3r/TriangleMesh.hpp"
#include "libslic3r/libslic3r.h"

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

// A smooth body with no flat face: an ellipsoid of 16 x 10 x 6 mm.
TriangleMesh make_ellipsoid()
{
    TriangleMesh mesh = make_sphere(1., 2. * PI / 90.);
    mesh.scale(Vec3f(8.f, 5.f, 3.f));
    return mesh;
}

} // namespace

TEST_CASE("Auto-orient of a body without flat faces does not depend on its starting rotation", "[Orient]")
{
    const Vec3d start = GENERATE(as<Vec3d>{}, Vec3d(0., 0., 0.), Vec3d(0.5, 0., 0.), Vec3d(0.3, 0.8, -0.5),
                                 Vec3d(1.9, 0.7, 2.4), Vec3d(1., -1.2, 0.4));
    // It ends up on its shortest axis, 6 mm high, whichever way it started.
    CHECK_THAT(oriented_height(make_ellipsoid(), start), WithinAbs(6., 0.05));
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
