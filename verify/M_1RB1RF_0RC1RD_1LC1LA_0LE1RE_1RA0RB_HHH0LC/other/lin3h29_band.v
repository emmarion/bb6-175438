From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e233_train lin3e242_fall lin3e242_limit lin3e249_guard lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e41_tow lin3e529_install lin3e93_sweep lin3e9_inv lin3e9_ret lin3h12_token lin3h25_failb lin3r_round lin3s3_ret lin3z07_band.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool.
From L3 Require Import lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e280_gap lin3e20_asc.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e41_tow lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3b2_rle lin3r_round lin3e233_train lin3e233_mark lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e249_guard lin3e242_fall lin3e242_limit lin3h25_failb lin3h12_token.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Transparent hitB_any.
Local Opaque hitB_any.
Local Opaque lin3e246_phase.stoppedOdd lin3e276_trail.left_labels lin3e276_enter.measured_child lin3e230_cost.thirdGap.
Theorem restore_hitB2 ds : forall ss r s n l p b v0 dst,
 let e:=finalSize (3+z3 (child_size ds) p) v0 in
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hittenB_any ds ss r s n l p b v0 dst ->
 exists y Bs, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ ge2 Bs /\
 dst=exit4 e (ls l (btoks Bs)) y 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v0 dst e A K Bd Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Hb). destruct Cap as (R0 & Xb & Hit & Gap).
   cbn [child_size] in *.
   destruct (lin3z07_band.hitB_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (a0 & Band & ->).
   exists a0,Bs. refine (conj Band (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (a0 & Us & Low & Ge & Run & A1).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold exit4 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
