From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e264_height lin3e264_layout lin3e267_class lin3e39_ncfz lin3e40_w3 lin3e268_profile lin3e137_cnt lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kL PL.
Lemma total_chunks m irr :
 cntA m irr < 8 * 4^(m+2).
Proof.
 pose proof (kL_closed m) as E.
 assert (P:(0<(4:Z)^Z.of_nat (m+2))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (B:Z.of_nat (4^(m+2))=(4^Z.of_nat (m+2))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
 unfold cntA. destruct (Nat.even m),irr;lia.
Qed.
Theorem frame_height m irr A b Q :
 2*pairsAt A Q<=cntA m irr -> extraCount b Q<=m.
Proof.
 intro H. pose proof (total_chunks m irr) as E.
 assert (B:Q-16*b<4^(m+2)) by (unfold pairsAt in H;lia).
 unfold extraCount. destruct (height_band (Q-16*b)) as (_ & _ & [J|L]);[lia|].
 destruct (le_dec (height (Q-16*b)-2) m);[assumption|].
 assert (4^(m+2)<=4^(height (Q-16*b)-1)) by (apply Nat.pow_le_mono_r;lia).
 lia.
Qed.
Lemma frame_width ka z :
 3<=ka -> z<ka -> 2*S (width ka z)<=PbK ka /\ width ka z<=PL ka 2.
Proof.
 intros K B. unfold width. split.
 - unfold PbK,P0K,lK. pose proof (LpN_lin (ka-1)). lia.
 - pose proof (P3_ka ka K). lia.
Qed.
Definition beyond_five m :=
 forall z,2<=z<m -> windows (m+3) (S z) ucb3 (width (m+3) z).
Theorem frame_covered m irr A b Q :
 2*pairsAt A Q<=cntA m irr -> beyond_five m ->
 covered (m+3) (extraCount b Q).
Proof.
 intros H G z B. pose proof (frame_height m irr A b Q H) as L.
 destruct (frame_width (m+3) z ltac:(lia) ltac:(lia)) as [R T].
 exact (conj R (conj T (G z ltac:(lia)))).
Qed.
