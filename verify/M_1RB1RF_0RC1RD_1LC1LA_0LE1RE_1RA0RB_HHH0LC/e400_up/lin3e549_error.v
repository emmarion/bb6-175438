From L3 Require lin3e27_geo lin3e288_reserve lin3e302_pure lin3e39_inst lin3e39_link lin3e41_tow lin3e42_fast lin3e549_fee lin3e549_weight.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e288_reserve lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition deviation d x G := Z.of_N G-(fromRow d x-2).
Definition corrected d x G := toRow d (nextCore d x) G-deviation d x G.
Definition projected d x := factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Definition cycleReady d x G := LvD d /\ RegA (dP d) /\
 payable4 d x /\ payable4 d (nextCore d x) /\ rich (dP d) G.
Local Opaque factor lin3e259_origin.income lin3e259_origin.linkPhi fromRow toRow nextCore.
Theorem corrected_mass d x G :
 cycleReady d x G -> upMass d (corrected d x G)=projected d x.
Proof.
 intros (D & R & A & B & T).
 apply (pass_mass d x (fromRow d x-2)).
 - exact (proj1 (proj2 D)).
 - pose proof (fromRow_exact d x D A). lia.
 - unfold corrected,deviation. pose proof (toRow_exact _ _ _ D R B T). lia.
Qed.
Theorem actual_mass d x G :
 cycleReady d x G ->
 upMass d (toRow d (nextCore d x) G)=
 projected d x+(lamNext (dlam d)-1)*deviation d x G.
Proof.
 intro H. rewrite <-(corrected_mass _ _ _ H).
 unfold upMass,corrected,vL. ring.
Qed.
Lemma ordinary_mass d x G :
 cycleReady d x G -> Z.of_N G=fromRow d x-2 ->
 upMass d (toRow d (nextCore d x) G)=projected d x.
Proof.
 intros H E. rewrite actual_mass by exact H. unfold deviation. rewrite E. ring.
Qed.
Definition sendNext d := scG (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Transparent nextCore.
Theorem corrected_step d x G H :
 cycleReady d x G -> cycleReady d (nextCore d x) H ->
 corrected d (nextCore d x) H=sendNext d (corrected d x G).
Proof.
 intros A B. pose proof (lamNext_ge _ (proj1 (proj2 (proj1 A)))) as L.
 apply (Z.mul_reg_l _ _ (lamNext (dlam d)-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ (kapLv (dlam d) (dkap d) (dP d)))).
 change (upMass d (corrected d (nextCore d x) H)=upMass d (sendNext d (corrected d x G))).
 rewrite (corrected_mass _ _ _ B).
 unfold upMass,sendNext. rewrite vL_scG.
 fold (upMass d (corrected d x G)). rewrite (corrected_mass _ _ _ A).
 unfold projected,nextCore. rewrite vL_T4G. ring.
Qed.
