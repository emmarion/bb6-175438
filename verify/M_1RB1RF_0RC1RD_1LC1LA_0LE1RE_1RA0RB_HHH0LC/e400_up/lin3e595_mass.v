From L3 Require lin3e223_place lin3e257_measured lin3e27_geo lin3e288_reserve lin3e39_inst lin3e504_hist lin3e523_paid lin3e530_ledger lin3e546_gate lin3e549_bounds lin3e549_gate lin3e549_normal lin3e549_second lin3e549_six lin3e550_scale lin3e551_call lin3e553_scan lin3e554_source lin3e555_age lin3e556_head lin3e557_band lin3e557_fields lin3e578_head lin3e595_range lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e523_paid lin3e530_ledger lin3e288_reserve.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_gate lin3e257_measured lin3e504_hist lin3e546_gate lin3e223_place lin3e549_bounds lin3e549_second lin3e549_normal lin3e549_six lin3e550_scale lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_call lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K onCall.
From L3 Require Import lin3e553_scan lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque upperAmount nearEnd regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source lin3e504_hist lin3e523_paid lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
From L3 Require Import lin3e556_head lin3e557_band lin3e557_fields lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent onCall.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_forget.atR lin3e257_forget.moveR due lin3e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
From L3 Require Import lin3e578_head lin3e595_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent regularPrice inputAt.
Local Open Scope Z_scope.
Lemma remove_gap l k r p delta :
 vL l k r=p+(l-1)*delta -> vL l k (r-delta)=p.
Proof. unfold vL. intros E. rewrite <- (Z.add_simpl_r p ((l-1)*delta)).
 rewrite <-E. ring.
Qed.
Theorem initial_mass k :
 (6<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=regularPrice k 0.
Proof.
 intro K. set (G:=Z.to_N (4096*(p4 (upperP k)*p4 (upperP k)))).
 assert (F:rich (upperP k) G) by (unfold rich,G;lia).
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*0+3) (2*0+1) G
     ltac:(lia) (root_ready_cycle k 0 G K (safe_small k 11 K ltac:(lia)) F)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B.
 pose proof (remove_gap _ _ _ _ _ B) as A.
 unfold initialUpper. rewrite (recover_price k 0 _ A). exact A.
Qed.
Theorem regular_mass k u :
 (6<=k)%nat -> vL lam3 (kap3K k) (ageBase k u)=regularPrice k u.
Proof.
 intro K. unfold ageBase,inputAt. rewrite scaled_mass,initial_mass by exact K.
 exact (eq_sym (price_shift k 0 u)).
Qed.
Local Open Scope nat_scope.
Lemma regular_amount k u z :
 6<=k -> rootCall k u z -> rootLimit k (callDate u) -> onCall k u z=ageBase k u.
Proof.
 intros K T R. assert (A:6<=k) by lia.
 destruct (proj2 (call_fields _ _ _ T)) as (G & F & E & Y).
 rewrite <-(recover_price _ _ _ (regular_mass k u K)). symmetry. apply recover_price.
 rewrite Y,root_forecast by exact A.
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*u+3) (2*u+1) G
     ltac:(lia) (root_ready_cycle k u G A R F)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B. rewrite E,Z.sub_diag,Z.mul_0_r,Z.add_0_r in B.
 exact B.
Qed.
Lemma regular_call_gate ka u z :
 (7<=ka)%nat -> rootCall ka u z -> rootLimit ka (callDate u) ->
 rootGate ka u.
Proof.
 intros K T L. assert (A:(6<=ka)%nat) by lia.
 destruct (proj2 (call_fields _ _ _ T)) as (G & Y & E & _).
 assert (D:callDate u=(2*rootAge u+3)%nat) by (unfold callDate,rootAge;lia).
 rewrite D in L. destruct (regular_gate _ _ _ K (at_four _ _ A L) Y) as (B & h & F).
 unfold rootGate. rewrite request_fields by exact A. rewrite <-E,N2Z.id,D.
 split;[reflexivity|]. split;[exact B|]. exists h,h,3%nat. exact F.
Qed.
