From L3 Require Import e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow.
From Coq Require Import Arith Lia ZArith.
From L3 Require lin3e27_geo.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e549_second lin3e549_curve lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The two lines have the same successor. Only their initial mass changes. *)
Fixpoint massAt (k:nat) (W:Z) (j:nat) : Z :=
 match j with O => W | S i => childWeight (PL k (S (S i))) (lamT (S i)) (massAt k W i) end.
Definition massR k := massAt k (basePrice k).
Lemma mass_scale k W c i : massAt k (c*W) i=c*massAt k W i.
Proof.
 induction i as [|i IH];cbn [massAt];[reflexivity|].
 rewrite IH. unfold childWeight. ring.
Qed.
Lemma lam_big i : 2^20<=lamT i.
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. change (2^20) with 1048576 in *. nia.
Qed.
Lemma massR_pos k j : (4<=k)%nat -> 0<massR k j.
Proof.
 intro K. induction j as [|j IH];cbn [massR massAt];[exact (base_positive k K)|].
 exact (lin3e598_upper.child_positive _ _ _ (lin3e40_w4.lamT_ge _) IH).
Qed.
