From BusyCoq Require BB62.
From L3 Require lin3e20_zone lin3e230_cost lin3e257_budget lin3e257_counts lin3e257_free lin3e257_gate lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e263_rule lin3e263_scheme lin3e263_tick lin3e273_local lin3e277_rows lin3e279_rows lin3e287_test lin3e292_send lin3e293_unwind lin3e294_gate lin3e38_up lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e230_cost lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_gate lin3e257_budget lin3e279_rows lin3e273_local lin3e257_free lin3e20_zone lin3e263_rule lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e258_scale lin3e292_send lin3e293_unwind lin3e287_test lin3e294_gate.
Local Open Scope nat_scope.
Definition finish d r (v:lin3e257_budget.fields) p : bool*N :=
 match v with
 | (j,_,Some g,Some gf)=>
   let P:=dP d in let x:=outR d r j in let far:=Z.to_N (thirdGap P gf) in
   (choice P x g far,amount P x g far p)
 | _=>(false,0%N)
 end.
Lemma last_size n (D:nat->ldat) :
 child_size (D 0::row_tail n D)=S (Pnx (dP (D n))).
Proof.
 revert D. induction n as [|n IH];intro D;[reflexivity|exact (IH (fun i=>D (S i)))].
Qed.
Local Opaque forecast lin3e259_origin.incoming lin3e259_origin.recover outR payable last_test choice amount thirdGap.
Lemma edge_result n (D:nat->ldat) mode Q r top s t p :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> stop_checks ds mode Q r top ->
 receipt ds (s::t) r p=finish (D n) (last_counter n D mode Q r) top p.
Proof.
 revert D mode Q r s t. induction n as [|n IH];intros D mode Q r s t ds L K T F X Tests.
 - destruct X as [_ [_ <-]]. destruct s as [[[rs B] [g|]] [gf|]];reflexivity.
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   cbv zeta in E. rewrite P,M in E.
   unfold ds in Tests. cbn [row_tail stop_checks valueAt] in Tests. rewrite (proj1 E) in Tests.
   destruct Tests as (C & Pay & Next).
   assert (R:rise (D 0) mode Q r=u).
   { unfold rise. unfold fullAt in C. apply Nat.eqb_eq in C. rewrite <-C. exact (proj2 E). }
   destruct (full_form _ _ _ A C) as (rs & B & g & gf & ->).
   pose proof (paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init Pay) as W.
   rewrite W in Next.
   unfold ds. cbn [row_tail receipt last_counter]. rewrite R.
   change (receipt (D 1::row_tail n (fun i=>D (S i))) (z::t)
    (forecast (D 0) r (brief (rs,B,Some g,Some gf))) p=finish (D (S n)) (last_counter n (fun i=>D (S i)) (older mode) (upperTime mode Q) u) top p).
   rewrite W.
   exact (IH (fun i=>D (S i)) (older mode) (upperTime mode Q) u z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Y Next).
Qed.
