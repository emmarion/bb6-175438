From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d28_dd.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Definition DDOK (Pt : nat) (e : Z) (Pb rho k u : nat) : Prop :=
  forall s, 1 <= s <= 2 * Lp Pt -> (0 <= UO Pt t1 s + e < 4)%Z ->
    roundT (enc (phiO Pt s)) t1 = Some (enc (phiO Pt (s - 1)), t1, 4) ->
    exists Y, ddcontact (enc (phiO Pt s)) = Some Y /\ iterC k Y tE = Some (enc (phiE Pb rho), tE, u).
Lemma ovfE4 P T : T = tE \/ T = t1 ->
  exists c, c <= 4 /\ roundT (enc (phiE P 0)) T = Some (enc (3 :: dg (blk P (Lp P - 1)) ++ [0]), T, c).
Proof.
  intros HT. destruct (rnd_blk P 0 (Lp_pos P)) as [e He].
  pose proof (bridge [] (blk P 0) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  exists (if e then 4 else 0). split; [destruct e; lia|]. unfold phiE. exact HB.
Qed.
