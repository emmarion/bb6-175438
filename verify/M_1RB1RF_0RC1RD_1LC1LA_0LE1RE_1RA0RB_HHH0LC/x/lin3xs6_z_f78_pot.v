(* lin3xs6_z_f78_pot: lin3f78_pot WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f78_pot. *)
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f78_pot.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lval mqZ mdZ mrZ.
Lemma iv_window r X kd hd y b st :
 rOK r -> 0<=X -> margin r X kd hd y b st ->
 szOf st=y /\ hok (hdOf st)=true /\ -4*p4 y<ivOf st<4*p4 y.
Proof. intros (R & _) HX F. exact (lin3f78_pot.iv_window 1073741824 X kd hd y b st ltac:(unfold lin3f10_guard.rOK;lia) HX (lin3xs6_rel.marginF_cap r X kd hd y b st R F)). Qed.
