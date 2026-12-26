From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e560_touch lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e572_start lin3e572_step lin3e582_flow lin3e583_pass lin3e572_depth lin3e583_depth lin3e615_edit lin3e615_parent lin3e599_lift lin3e617_path lin3e779_lift lin3e584_row lin3e584_plan lin3e598_fund lin3e642_pay lin3e686_room lin3e550_first lin3e597_cut lin3e686_chain lin3e687_link lin3e687_row lin3e780_tip lin3e598_cash lin3e688_leaf.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pricedPlan D C g x v q p e :=
 S q=clockAt D 1 /\ q<limit x /\ exists z w,routeDepth x v q false p z /\
   routeAt (dP (desc x)) (rowIn (desc x) (base x) q) false p z true e w /\
   w<>[] /\ cheapTip e w /\ forall y,callers D (dP (desc x)) (rowIn (desc x) (base x))
       (paidRows y w) C g 1 (lin3e520_gaps.fresh (y+2)).
Theorem priced_lift C0 g i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ forall q p e D0,
   pricedPlan D0 C0 g y u q p e ->
   pricedPlan ((desc x,base x)::D0) C0 g x v (parentDate q) p e.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split;[unfold routeFrom;rewrite E,H;exact U|].
 intros q p e D0 (Clock & Q & z & w & A & R & N & Tip & Grow).
 unfold routeDepth in A. rewrite E,H in A.
 destruct (V q false p z ltac:(lia) A) as (s & S0 & J).
 destruct B as (M & _ & _ & _ & _ & F & Y & _).
 split;[cbn [clockAt];unfold parentDate,thirdDate in *;lia|].
 split;[unfold parentDate,thirdDate in *;lia|].
 destruct D as (I0 & L & K).
 assert (C:rowIn (desc y) (nextBase (desc x) (base x))=childClock (desc x) (base x)).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 rewrite E,I0,C in R,Grow.
 destruct (early_receipt _ _ q _ p _ e _ M (fun l Z=>F l ltac:(lia)) J R)
    as (a & b & Z0 & W & O).
 exists a,b. split.
 - apply (route_join _ _ 0 (thirdDate q) 3 _ _ _ _ _ _ _ _ _ S0). exact Z0.
 - split;[exact W|]. split.
   + intro B. subst b. exact (N (eq_sym (proj2 (proj2 O)))).
   + split.
     { unfold cheapTip. rewrite tip_tail, (proj2 (proj2 O));[exact Tip|rewrite (proj2 (proj2 O));exact N]. }
     intro t. apply (oneCaller _ _ _ _ (paidRows t w) _ _ _ _ M).
     * rewrite <-Clock. exact (paid_parent _ _ _ _ _ t O N).
     * exact (Grow t).
Qed.
Theorem priced_projection C g I (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink I (rows j) (rows (S j))) ->
 routeFrom (rows 0) I v ->
 exists u,routeFrom (rows depth) I u /\ forall q p e D,
 pricedPlan D C g (rows depth) u q p e ->
 pricedPlan (parents rows depth++D) C g (rows 0) v (Nat.iter depth parentDate q) p e.
Proof.
 intros L T. induction depth as [|d IH].
 - exists v. exact (conj T (fun _ _ _ _ A=>A)).
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & F).
   destruct (priced_lift C g _ _ _ _ (L d ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q p e D A.
   assert (E:Nat.iter (S d) parentDate q=Nat.iter d parentDate (parentDate q)).
   { clear. induction d as [|d IH];[reflexivity|]. exact (f_equal parentDate IH). }
   rewrite E. cbn [parents]. rewrite <-app_assoc. exact (F _ _ _ _ (B _ _ _ _ A)).
Qed.
From L3 Require Import lin3e582_flow lin3e560_touch lin3e572_start lin3e598_cash lin3e688_leaf lin3e779_lift lin3e617_path lin3e615_edit lin3e520_gaps.
Import ListNotations.
Local Open Scope nat_scope.
Lemma priced_leaf d r n p I v :
 RegA (dP d) -> spacing (dP d) p -> rowFund d r 0 ->
 0<n -> routeFrom (rowDataOf d r n p) I v ->
 pricedPlan [] (dP d) (rowIn d r) (rowDataOf d r n p) v 0 p (dbHeight (dP d) p).
Proof.
 intros R S0 F H [N _].
 split;[reflexivity|]. split;[exact H|].
 exists (singleton (dP d) v),(paidContact (dP d) p r v).
 split;[repeat split;reflexivity|].
 split;[exact (include_action _ _ _ _ _ _ _ _ (proj2 (narrow_contact d p r v R S0 F N)))|].
 split;[discriminate|]. split;[exact (tip_bound d p r v R S0 F N)|]. intro y.
 assert (E:paidRows y (paidContact (dP d) p r v)=lin3e520_gaps.fresh (y+2)).
 { unfold paidContact,lin3e520_gaps.fresh. replace (y+2-2) with y by lia. reflexivity. }
 rewrite E. constructor.
Qed.
Theorem priced_row k x y z I v :
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 routeFrom (fundedPlan k y z) I v ->
 pricedPlan [] (dP (profile k z)) (rowIn (profile k z) (amount k z)) (fundedPlan k y z) v 0 (altitude k z) (dbAt k z).
Proof.
 intros K X Y L V.
 assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 apply (priced_leaf (profile k z) (amount k z) (rowCap k y z) (altitude k z) I v R
    (proj1 (reserve_space k z K ltac:(lia)))).
 - destruct (Nat.eq_dec z 0) as [->|Z0].
   + exact (first_funded k x y K X Y 0 ltac:(lia)).
   + set (a:=k-6-z).
     destruct (full_link k z a _ K ltac:(lia) ltac:(unfold a;lia)
        (ready_all k z a K ltac:(lia) ltac:(unfold a;lia)) (le_n _))
       as (_ & _ & _ & _ & _ & _ & F & _). exact F.
 - destruct z;unfold rowCap.
   + pose proof (regular_span k x y K X Y). lia.
   + pose proof (left_enough (k-6-S z)). lia.
 - exact V.
Qed.
