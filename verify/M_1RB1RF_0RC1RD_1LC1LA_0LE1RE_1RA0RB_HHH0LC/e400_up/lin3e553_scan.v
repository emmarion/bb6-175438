From L3 Require lin3e27_geo lin3e313_index lin3e318_probe lin3e39_inst lin3e549_normal lin3e550_gain.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_normal lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e313_index lin3e318_probe.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque choice first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Transparent first_bad choice.
Fixpoint backScan d r n fuel :=
 match fuel,n with
 | S f,S k => if admissible d r k then n else backScan d r k f
 | _,_ => n
 end.
Definition nearEnd d r n := probe 3 d r n (backScan d r n 74).
Definition upperAmount ka u := (regularPrice ka u-kap3K ka)/(lam3-1).
Lemma recover_price ka u r :
 vL lam3 (kap3K ka) r=regularPrice ka u -> upperAmount ka u=r.
Proof.
 intro E. unfold upperAmount. rewrite <-E. unfold vL.
 replace ((lam3-1)*r+kap3K ka-kap3K ka) with (r*(lam3-1)) by ring.
 apply Z.div_mul. pose proof (proj1 high_scale). lia.
Qed.
