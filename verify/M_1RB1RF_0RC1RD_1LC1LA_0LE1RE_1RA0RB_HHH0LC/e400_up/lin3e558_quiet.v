From L3 Require lin3e257_budget lin3e257_forget lin3e34_tr lin3e41_cyc lin3e41_tow lin3e503_direct lin3e525_raw lin3e525_tick lin3e551_read.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e41_cyc lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e503_direct.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e525_raw lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition pocket P M (v:fields) :=
 let '(_,G,a,b):=v in lin3e34_tr.GI P M ([],G,a,b).
Definition stocked P M z := pocket P M (visible z).
Lemma read_stock P M rs G a b t :
 stocked P M (lvOf P (rs,G,a,b)::t) <-> lin3e34_tr.GI P M (rs,G,a,b).
Proof. unfold stocked. rewrite visible_row. destruct a,b;reflexivity. Qed.
Lemma give_stock P M s t :
 lin3e34_tr.GI P M s -> stocked P M (lvOf P s::t).
Proof. destruct s as [[[rs G] a] b]. apply read_stock. Qed.
Definition settled d r rs (a:option N) :=
 budgeted d r rs /\
 match a with
 | None=>True
 | Some _=>merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs)
 end.
Lemma quiet_rise d r rs G a b t :
 let P:=dP d in let z:=lvOf P (rs,G,a,b)::t in
 phaseR (visible z)<>3 -> stocked P (dM d) z -> settled d r rs a ->
 exists w, Rise P r z w /\ stocked P (dM d) w /\ tl w=t.
Proof.
 intros P z. unfold z,P. rewrite visible_row,read_stock.
 intros N H [B F]. pose proof B as [D [U L]].
 destruct a as [g|].
 - destruct b as [gf|];[contradiction|].
   destruct H as [E H]. change (G=sixGap (dP d)) in E. subst G.
   exists (lvOf (dP d) (mgS (dP d) r rs g)::t).
   split;[exact (RiseMerge d r rs g t B (conj eq_refl H) F)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t (conj eq_refl H) L F)).
 - exists (lvOf (dP d) (plS (dP d) r rs G b)::t).
   split;[exact (RisePlace d r rs G b t B H)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
