From L3 Require lin3e108_end lin3e15_cross lin3e15_ucls lin3e227_upper lin3e269_middle lin3e270_range lin3e316_wide lin3e41_tow lin3e675_drop lin3e678_scale lin3e695_band lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e41_tow lin3e316_wide lin3e675_drop.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque UKg AP lin3b1_jump.LpN.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e678_range.endBand.
Local Open Scope nat_scope.
Local Transparent lin3e678_range.startBand.
From L3 Require Import lin3e678_scale lin3e269_middle lin3e270_range.
Local Open Scope nat_scope.
Local Opaque lin3e678_range.startBand lin3e9_inv.kap.
From L3 Require Import lin3e695_band.
Local Open Scope nat_scope.
Local Opaque mZ dropScale dropAt.
Definition linedUp d :=
 let P:=dP d in let h:=dh d in
 wide d /\ 1<=h /\ exists T q,
 room P h T /\ (AP P-(dc d-3)=T+q*mZ h)%Z.
Lemma digit_bound d :
 wide d -> (Z.of_N (ub (dcl d))<=3)%Z.
Proof.
 intros (_ & _ & _ & W).
 unfold WokG in W. cbv zeta in W.
 do 3 (apply andb_prop in W as [W _]).
 apply andb_prop in W as [_ W]. apply Z.eqb_eq in W.
 pose proof (Z.mod_pos_bound (dc d) 4 ltac:(lia)). lia.
Qed.
Local Opaque WokG.
Lemma lined_residue d x :
 let P:=dP d in let cl:=dcl d in let h:=dh d in
 linedUp d -> (x mod mZ h=dc d)%Z -> (AP P<x)%Z ->
 clearDigit cl P h x /\ (AP P+uD cl+Z.of_N (ub cl)<x)%Z.
Proof.
 intros P cl h (W & B & T & q & (S0 & Z0 & L & U) & E) X G.
 pose proof (digit_bound d W) as F. destruct W as [R [_ [A _]]].
 pose proof (proj1 R) as N. fold P cl h in S0,Z0,L,U,E,F,A,N.
 pose proof (mZ_4 h) as M. unfold powZ in Z0,U. pose proof (mZ_pos h) as H.
 pose proof (N2Z.is_nonneg (ub cl)) as D.
 pose proof (Z.div_mod x (mZ h) ltac:(lia)) as V.
 set (c:=(q-x/mZ h)%Z).
 assert (J:(AP P+uD cl-(x-Z.of_N (ub cl))=
    T-3+uD cl+Z.of_N (ub cl)+c*mZ h)%Z).
 { unfold c. rewrite Z.mul_sub_distr_r, (Z.mul_comm (_ / _)). lia. }
 assert (I:(0<T-3+uD cl+Z.of_N (ub cl)<mZ h)%Z) by lia.
 split.
 - unfold clearDigit. rewrite J,Z_mod_plus_full,Z.mod_small by lia. lia.
 - destruct (Z_lt_ge_dec c 0) as [Q|Q].
   + pose proof (Z.mul_le_mono_nonneg_r c (-1) (mZ h) ltac:(lia) ltac:(lia)). lia.
   + pose proof (Z.mul_nonneg_nonneg c (mZ h) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem aligned_drop d x :
 let P:=dP d in let K:=dropScale (dcl d) (UKg P-x) in
 linedUp d -> (x mod mZ (dh d)=dc d)%Z ->
 (AP P<x<tollL P)%Z -> dh d<=K<P /\ dropAt d x K.
Proof.
 intros P K L X [A B]. destruct (lined_residue d x L X A) as [C Q].
 destruct L as [W [H [T [q [[J _] _]]]]].
 unfold tollL in B. rewrite <-UKg_C in B. fold P in C,Q,J.
 destruct (clear_landing (dcl d) P (dh d) x ltac:(lia)
    (proj1 (proj1 (proj2 (proj2 W)))) C (conj Q B)) as [U E].
 fold K in U,E. split;[exact U|]. apply wide_drop;[exact W|].
 split;[fold P;lia|]. split;[lia|]. split;[exact X|].
 unfold tollL. rewrite <-!UKg_C. fold P.
 replace (x-UKg P+UKg K)%Z with (UKg K-(UKg P-x))%Z by lia. exact E.
Qed.
