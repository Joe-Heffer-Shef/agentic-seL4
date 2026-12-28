/*
 * What seL4's capDL loader does last (sandbox/system/capdl/capdl.cmake adds the call).
 */

#ifndef AGENTIC_CAPDL_FINISH_H
#define AGENTIC_CAPDL_FINISH_H

#include <capdl.h>
#include <sel4/sel4.h>

/* Delete the capabilities that seL4's integrity theorem does not allow. `originals` has the
 * loader's own capability to each object of the specification. */
void agentic_capdl_finish(const CDL_Model *spec, const seL4_CPtr *originals);

#endif /* AGENTIC_CAPDL_FINISH_H */
