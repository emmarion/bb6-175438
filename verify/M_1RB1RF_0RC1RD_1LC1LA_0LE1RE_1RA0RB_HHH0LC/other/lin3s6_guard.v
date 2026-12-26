From L3 Require lin3s4_guard lin3s4_iter.
From L3 Require Import lin3s4_sim.
Definition try_iterV := lin3s4_guard.guardedW lin3s4_iter.try_iter.
Theorem try_iterV_sound : MSound try_iterV.
Proof. exact (lin3s4_guard.guardedW_sound _ lin3s4_iter.try_iter_sound). Qed.
