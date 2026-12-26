From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e330_generate lin3e111_item lin3e123_tg lin3e123_chk lin3e330_five lin3e333_return.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fast_gap ka h f :=
 (Z.to_N (fastGain ka (h+2) (S (2+f))-3)+3)%N.
Lemma five_marker : gapb (fast_gap 5 h5 f5) 3 62792 62793=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma classify h rho lo hi :
 gapb h rho lo hi=true -> inItB (XM h) (toIt (JMc rho lo hi)).
Proof. exact (gapb_ok h rho lo hi). Qed.
Local Opaque fastGain.
Theorem actual_marker :
 inItB (XM (start_gap 5 h5 f5)) (toIt (JMc 3 62792 62793)).
Proof.
 apply classify. rewrite numeric_gap by lia. fold (fast_gap 5 h5 f5). exact five_marker.
Qed.
