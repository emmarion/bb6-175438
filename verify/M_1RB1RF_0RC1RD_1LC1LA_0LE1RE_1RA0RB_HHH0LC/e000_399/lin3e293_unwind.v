From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c9_glue lin3e20_asc lin3e223_place lin3e230_cost lin3e257_budget lin3e257_gate lin3e258_forecast lin3e277_rows lin3e279_rows lin3e280_gap lin3e292_choose lin3e292_return lin3e292_room lin3e292_send lin3e293_walk lin3e34_tr lin3e41_tow lin3e93_sweep lin3e9_inv lin3e9_ret lin3m2_ahalf lin3r_round lin3r_rules.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate lin3e257_budget lin3e20_asc lin3e9_inv lin3e279_rows lin3e34_tr lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3m2_ahalf lin3e292_room lin3e292_return lin3e292_choose lin3e293_walk lin3e292_send lin3e93_sweep.
Local Open Scope nat_scope.
Fixpoint receipt ds (ss:list lst) r p {struct ds} : bool*N :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let far:=Z.to_N (thirdGap P gf) in
    match tail with
    | []=>(choice P x g far,amount P x g far p)
    | _::_=>receipt tail t (forecast d r (length rs,G,Some g,Some gf)) p
    end
 | _,_=>(false,0%N)
 end.
Definition rebuilt_tail ds p (answer:bool*N) R :=
 let o:=fst answer in
 afterWord o (sizeAt o (child_size ds) p)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (p+child_size ds)<=Z.of_N (snd answer-2))%Z.
Local Opaque choice amount thirdGap outR coin forecast restored bigToken lin3e276_trail.left_labels lin3e276_enter.measured_child.
Theorem direct_unwind ds ss r s n l Rt p c :
 let answer:=receipt ds ss r p in let a:=snd answer in
 separation (child_size ds) p -> WOv (S (S p)) *> 0inf=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists R R0 Bs b, rebuilt_tail ds p answer R /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l answer a A E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & Stop). rewrite <-E in Stop.
   destruct (send_direct _ _ _ _ _ _ p _ _ A M Stop) as (K & V & Run).
   set (o:=fst answer).
   destruct (as_walk o (sizeAt o (child_size [d]) p) l Bs a K) as (R & R0 & Us & b & F & Ge & L & Eq & Gap).
   change (c -[tm]->+ backState o (sizeAt o (child_size [d]) p) (ls l (btoks Bs)) (N.to_nat a)) in Run.
   rewrite Eq in Run.
   exists R,R0,(Us++Bs),b. split;[exact (conj F (conj K V))|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split;[exact Run|].
   rewrite lin3e9_ret.gapsR_app,Gap. exact (restore_row _ _ _ _ _ _ a R X).
 - destruct (IH z _ u m (ls l (btoks Bs)) A E T)
     as (R & R0 & Us & b & F & Ge & L & Run & Gap).
   exists R,R0,(Us++Bs),b. split;[exact F|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split.
   + unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (e::t) z (forecast d r (brief (rs,G,Some g,Some gf))) a R) X).
Qed.
