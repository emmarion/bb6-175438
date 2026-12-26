From L3 Require lin3e20_zone lin3e41_tow lin3e437_six lin3e514_deficit lin3e549_curve lin3e549_normal lin3e550_first lin3e554_source lin3e555_age lin3e565_tail lin3e566_law lin3e566_weight lin3e570_ready lin3e570_row lin3e572_depth lin3e572_frame lin3e572_real lin3e573_guard lin3e573_order lin3e578_four lin3e579_capital lin3e583_block lin3e583_depth lin3e584_cash lin3e584_plan lin3e595_mass lin3e597_cut lin3e598_cash lin3e598_upper lin3e601_four lin3e642_call lin3e643_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e566_weight lin3e570_row lin3e570_ready lin3e573_order lin3e583_block.
Import ListNotations.
From L3 Require Import lin3e643_chain lin3e642_call lin3e601_four lin3e584_plan lin3e572_depth lin3e573_guard lin3e437_six lin3e572_real lin3e572_frame lin3e579_capital lin3e583_depth lin3e584_cash lin3e598_upper lin3e555_age lin3e554_source lin3e566_law lin3e595_mass lin3e549_normal lin3e549_curve lin3e514_deficit lin3e597_cut lin3e598_cash lin3e550_first lin3e578_four lin3e565_tail.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile amount capital.
Lemma next_name I x y :
 routeLink I x y -> 1<=limit y -> (0<cash x)%Z ->
 Pnx (dP (desc x))=dP (desc y) /\
 childClock (desc x) (base x)=rowIn (desc y) (base y) /\ (0<cash y)%Z.
Proof.
 intros L H B. pose proof (route_cash I x y L H) as U.
 destruct L as ((P & S0 & K) & A & _ & _ & _ & _ & _ & _ & T & _).
 split;[symmetry;exact P|]. split.
 - unfold childClock,rowIn,childTerm. rewrite A,S0,K. reflexivity.
 - rewrite U. exact (child_positive _ _ _ (proj1 (proj2 (route_lv _ _ _ (T 0 ltac:(lia))))) B).
Qed.
Lemma three_names I x y z :
 routeLink I x y -> routeLink I y z -> 1<=limit y -> 1<=limit z ->
 (0<cash x)%Z ->
 named [(desc x,base x);(desc y,base y);(desc z,base z)]
   (dP (desc x)) (rowIn (desc x) (base x)).
Proof.
 intros A B H J P. destruct (next_name _ _ _ A H P) as (E & F & U).
 destruct (next_name _ _ _ B J U) as (G & K & V).
 exact (conj eq_refl (conj eq_refl (conj P (conj E (conj F (conj U
    (conj G (conj K (conj V Logic.I))))))))).
Qed.
Local Transparent capital.
Theorem frame_named k :
 7<=k -> named (frameRows k) (upstairs k) (ageBase k).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (B:(0<cash (secondData k x))%Z).
 { change (0<capital (secondD k) (initialUpper k))%Z.
   unfold capital. rewrite scale3_here,offset3_here,initial_mass by lia.
   unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. exact (base_positive k ltac:(lia)). }
 assert (L:1<=thirdLength x) by (pose proof (proj1 Y);pose proof (proj1 (proj2 Y));lia).
 assert (M:1<=thirdLength y) by (pose proof (regular_span k x y K X Y);lia).
 pose proof (three_names _ (secondData k x) (thirdData k x) (fourthData k y)
    (T 0 ltac:(lia)) (T 1 ltac:(lia)) L M B) as H.
 rewrite <-(initial_plan k y 0 0) in H.
 rewrite <-size_second,<-input_second. exact H.
Qed.
