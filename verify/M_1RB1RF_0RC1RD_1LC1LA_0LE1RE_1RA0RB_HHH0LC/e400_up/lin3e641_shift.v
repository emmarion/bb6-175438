From L3 Require lin3e27_geo lin3e302_positive lin3e302_pure lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e42_fast lin3e549_error lin3e555_order lin3e566_weight lin3e572_step lin3e573_order lin3e630_seed lin3e634_seed lin3e635_ready lin3e635_step lin3e641_rate lin3e641_seed.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e302_positive lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e42_fast lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor lamNext lamT kapT lin3e305_room.row_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e555_order lin3e641_seed.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e630_seed lin3e549_error lin3e634_seed lin3e572_step.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e641_rate lin3e635_ready lin3e635_step lin3e573_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital next_input lin3e570_row.rowPrice childWeight.
Local Transparent capital.
Lemma delivered_mass d r f h :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 ->
 fourFund d r h -> fourFund d r (h+4) ->
 capital f (next_input d r h)=
 (factor (dP d) (dlam d)*(gainAt (dlam d) (h-1) (h/2-1)*capital d r))%Z.
Proof.
 intros R [_ [L C]] H M F G.
 pose proof (odd_ready _ _ _ R H M F G) as A.
 rewrite (odd_exact d r h R H M F).
 rewrite <-(mass_mark d r (h-1) (h/2-1) (proj1 A) ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)).
 unfold capital at 1. rewrite L,C. exact (corrected_mass _ _ _ A).
Qed.
Local Open Scope Z_scope.
Local Transparent childWeight.
Lemma first_two l P V h : 2<=l -> 0<V -> (h=3 \/ h=5)%nat ->
 0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=childWeight P l V.
Proof.
 intros L B E. pose proof (factor_pos P l L) as U.
 assert (M:2<=muL l) by (unfold muL;lia).
 change (0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=factor P l*(muL l*(l^3*V))).
 split.
 - unfold gainAt. repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (Z.mul_assoc (muL l)).
   apply Z.mul_le_mono_nonneg_r;[lia|].
   rewrite <-(Z.pow_1_r (muL l)) at 1.
   change (gainAt l (h-1) (h/2-1)<=gainAt l 4 1).
   destruct E as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
Local Open Scope nat_scope.
Definition rowCredit k i d r a :=
 dP d=PL k (S i) /\ dlam d=lamT i /\ dkap d=kapT k i /\
 covers k i (capital d r) (bound_age a).
Theorem credit_transfer k i d r f h a :
 rowCredit k i d r (S a) -> RegA (dP d) -> nextRow d f ->
 (h=3 \/ h=5) -> fourFund d r h -> fourFund d r (h+4) ->
 rowCredit k (S i) f (next_input d r h) a.
Proof.
 intros (P & L & C & T) R N H F G. destruct N as [X [Y Z0]].
 unfold rowCredit. rewrite X,Y,Z0,(delivered_mass d r f h R (conj X (conj Y Z0))
   ltac:(lia) ltac:(destruct H as [->| ->];reflexivity) F G),P,L,C.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exact (covers_child k i _ a _ T (first_two _ _ _ h (lamT_ge i) (proj1 T) H)).
Qed.
