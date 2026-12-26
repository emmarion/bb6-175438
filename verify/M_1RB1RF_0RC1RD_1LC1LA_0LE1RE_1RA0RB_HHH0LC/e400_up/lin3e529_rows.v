From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e203_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e257_budget lin3e257_gate lin3e258_forecast lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e34_tr lin3e366_train lin3e371_row lin3e41_tow lin3e529_install lin3e529_send lin3e9_inv lin3e9_ret lin3r_round lin3r_rules lin3s3_ret lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e257_budget lin3e258_forecast lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e203_ret lin3e366_train lin3e371_row lin3e20_asc lin3e529_install lin3e233_mark.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e257_gate.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
From L3 Require Import lin3e529_send.
Local Open Scope nat_scope.
Local Opaque pricePair paidOut coin forecast bigToken outR.
Fixpoint quote (ds:list ldat) (ss:list lst) r e {struct ds} : Z*Z :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => pricePair (dP d) (outR d r (length rs)) g gf e
    | _::_ => quote t z (forecast d r (length rs,G,Some g,Some gf)) e
    end
 | _,_ => (0%Z,0%Z)
 end.
Theorem settle ds ss r s n l e h rear Rt c :
 let z:=sizeD (child_size ds) (e-2) in
 scales3 (child_size ds) (e-2) -> stored e h rear Rt ->
 (2*power z<=Z.of_nat h)%Z ->
 stopped_rows ds ss r s n l Rt c ->
 exists v f Bs,
 paidOut z h (quote ds ss r e) v f /\ ge2 Bs /\
 c -[tm]->* lin3w_wipe.CHr (ls l (btoks Bs)) [2;v] [Tp] (end_train z f rear) /\
 forall R P, gapsR Bs ([S0]^^(v-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat v)) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l size Scale Train Funds T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|b t].
 - destruct T as (-> & Stop).
   destruct (exact_back _ _ _ gf _ _ _ _ _ _ _ _ Scale Train Funds M Stop) as (v & f & Cost & Run).
   exists v,f,Bs. refine (conj Cost (conj Y (conj Run _))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace (v-2) with (N.to_nat (N.of_nat v-2)) by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' u m (ls l (btoks Bs)) Scale Train Funds T) as (v & f & Us & Cost & Ge & Run & A).
   exists v,f,(Us++Bs). split;[exact Cost|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (b::t) z r' (N.of_nat v) R) X).
Qed.
