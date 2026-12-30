(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require lin3w11_mass.
From L3 Require Import e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf
 e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow e415_to_e415_join
 e445_to_i49_final e495_to_e498_short e595_to_e595_mass ex6_to_ex6_wave h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h42_mass.
(* At the first two blocks the prefix gives exactly the two payments
   needed for the ordinary row law. These fix the child's opening mass. *)
Import lin3e41_tow lin3e27_geo lin3e302_pure lin3e549_weight lin3e566_stream lin3e566_weight lin3e570_ready lin3h32_line.
Local Open Scope Z_scope.
Lemma clock_mass e W r U :
 lin3x17_row.rowPrefix e W r U -> (12<=U)%nat ->
 lin3e573_order.capital (lin3e267_class.descriptor (dLevel e) (dRow e)) (rowSend e r 0)=
 childWeight (dP e) (dlam e) W.
Proof.
 intros HR HU. assert (Ready:rowReady e r 0).
 { apply lin3e583_block.route_ready;[exact (proj1 (proj2 HR))| |];
   apply (lin3ex6u_c_h50_bridge.rect_paid e W r U HR);lia. }
 rewrite <-(lin3ex6u_c_h50_bridge.base_mass e W r U HR). exact (start_mass _ _ Ready).
Qed.
End lin3h42_mass.

Module lin3xk4_tight.
(* Both stacks follow the same schedule through the tenth visit at
   the top. The ordinary starting amount pays for this entire prefix.
   At line mass every price is smaller by the same factor. *)
Import lin3e39_inst lin3e27_geo lin3h32_line lin3h32_rows lin3w11_mass
 lin3e641_seed lin3e641_rate lin3e304_many.
Local Open Scope Z_scope.
Definition rootPrice b k :=
 lin3e302_pure.factor (lin3e223_place.upperP k) lam2*(muL lam2*(lam2^2*lin3h68_root.startMassL b k)).
Definition entryMass b k := massAt k (rootPrice b k).
Definition prefixLimit k j := bound_age (k-4-j).

Lemma scaled b k j : (4<=k)%nat ->
 let W:=entryMass b k j in
 0<W<=massR k j /\ lin3ex6_wave.carried k j W.
Proof.
 intro K. pose proof (massR_pos k j K) as P. pose proof (row_mass k j K) as E.
 destruct b.
 - split;[change (0<money k j<=massR k j);lia|].
   rewrite <-Z.mul_1_l. apply lin3ex6_wave.carried_chain;[exact K|left;reflexivity].
 - split;[exact (conj P (Z.le_refl _))|].
   change (lin3ex6_wave.carried k j (massR k j)). rewrite <-E.
   apply lin3ex6_wave.carried_chain;[exact K|right;reflexivity].
Qed.
Lemma priced b k j : (j+4<=k)%nat ->
 let t:=prefixLimit k j in
 cfL (lamT (S j)) t (t/2)*entryMass b k j<threshold k (S j).
Proof.
 intros J t. refine (Z.le_lt_trans _ _ _ _ (covered_price k _ _ _ t ltac:(lia) (budget k j ltac:(lia) J) (le_n _))).
 apply Z.mul_le_mono_nonneg_l;[|exact (proj2 (proj1 (scaled b k j ltac:(lia))))].
 apply (Z.le_trans _ 1);[lia|apply cf_pos]. pose proof (lin3e669_origin.turn_rate (S j));lia.
Qed.
Lemma prefix_room k i : (i+5<=k)%nat -> (12<=prefixLimit k i)%nat.
Proof.
 intro I. unfold prefixLimit. replace (k-4-i)%nat with (S (k-4-S i)) by lia. cbn [bound_age]. lia.
Qed.
End lin3xk4_tight.
