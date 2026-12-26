From L3 Require lin3e257_counts lin3e257_free lin3e257_gate lin3e257_jump lin3e258_scale lin3e263_age lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e285_index lin3e287_test lin3e288_table lin3e289_lower lin3e290_sizes lin3e294_gate lin3e295_lift lin3e38_up lin3e390_depth lin3e391_top lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e257_counts lin3e257_free lin3e257_jump lin3e258_scale lin3e283_age lin3e283_scheme lin3e287_test lin3e289_lower lin3e290_sizes lin3e390_depth lin3e391_top lin3e285_index lin3e283_test lin3e263_age lin3e263_rule lin3e288_table lin3e294_gate lin3e295_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint column_input h (D:nat->ldat) z Q r {struct h} :=
 match h with
 | 0=>r
 | S k=>column_input k (fun i=>D (S i)) (over z) (age z Q)
    (rise (D 0%nat) (source z) Q r)
 end.
Fixpoint column_fits h (D:nat->ldat) z Q r {struct h} :=
 match h with
 | 0=>True
 | S k=>(outR (D 0%nat) r (countAt (source z) Q)<=dM (D 0%nat))%Z /\
    column_fits k (fun i=>D (S i)) (over z) (age z Q)
      (rise (D 0%nat) (source z) Q r)
 end.
Lemma full_shift z Q i :
 ready_date z Q -> fullAt (Q+i)=true ->
 age z (Q+i)=age z Q+i/4 /\ S i/4=S (i/4).
Proof.
 intros L F. unfold fullAt in F. apply Nat.eqb_eq in F.
 pose proof (Nat.div_mod i 4 ltac:(lia)) as M.
 rewrite M,clock_position in F by (destruct L;try lia;apply Nat.mod_upper_bound;lia).
 rewrite F in M. split.
 - rewrite M at 1. apply upper_position. exact L.
 - replace (S i) with (0+S (i/4)*4) by lia. rewrite Nat.div_add by lia. reflexivity.
Qed.
Local Opaque lin3e259_origin.incoming rise affineAt outR lin3e290_peak.fits_at.
Theorem column_correct h (D:nat->ldat) z Q r i top s t e :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0%nat) -> TInv ds (s::t) -> Firstd (D 0%nat) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> uniform h D ->
 synced h z Q i -> appendRow ds e z (Q+i)<>[] ->
 sized h D z Q r (S i) ->
 column_fits h D z (Q+i) (affineAt (D 0%nat) r i) /\
 column_input h D z (Q+i) (affineAt (D 0%nat) r i)=
   affineAt (D h) (top_input h D z Q r) (visits_up h i).
Proof.
 revert D z Q r i s t. induction h as [|h IH];intros D z Q r i s t ds L K T F X U Y Full Test.
 - exact (conj I eq_refl).
 - destruct X as [A Next]. destruct t as [|p t];[contradiction|].
   change ((if fullAt (Q+i) then appendRow (row_tail (S h) D) e (over z) (age z (Q+i)) else [])<>[]) in Full.
   destruct (fullAt (Q+i)) eqn:C;[|contradiction].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   destruct (U 0 ltac:(lia)) as [W G].
   destruct Y as [Ready Y]. destruct Test as [Fit Rest].
   destruct (income_step (D 0%nat) (D 1) (source z) Q r i s u (proj1 L) (proj1 (proj2 (proj2 L))) K J W G
       (proj1 T) F (proj1 Init) A (proj1 Ready) C Fit) as [B R].
   change (first_input (D 0%nat) z Q r=u) in B.
   destruct (full_shift _ _ _ Ready C) as [Eq Up].
   rewrite Eq in Full. rewrite B,Up in Rest.
   destruct (IH (fun j=>D (S j)) (over z) (age z Q) u (i/4) p t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Y Full Rest)
     as [Fits Same].
   cbn [column_fits column_input top_input visits_up]. rewrite R,Eq,B.
   split;[split;[|exact Fits]|exact Same].
   specialize (Fit (Nat.lt_0_succ i)). replace (S i-1) with i in Fit by lia. exact Fit.
Qed.
