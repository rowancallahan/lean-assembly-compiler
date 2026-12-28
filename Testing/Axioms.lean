-- SPDX-License-Identifier: GPL-2.0-only
-- The theorems, and the axioms they use; test.sh accepts only propext, Classical.choice, Quot.sound.
import Proofs.Lookup
import Proofs.EndpointInv
import Proofs.SendIpc
import Proofs.LookupBytes
#print axioms Refine.resolve_address_bits_corres
#print axioms Refine.lookup_slot_for_thread_corres
#print axioms SEL4.sendIPC_inv
#print axioms SEL4.receiveIPC_inv
#print axioms Refine.tcbSchedEnqueue_corres
#print axioms Refine.send_ipc_corres
#print axioms BytesLookup.lookup_bytes_eq
