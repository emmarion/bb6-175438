From L3 Require lin3e257_budget lin3e257_forget lin3e257_jump lin3e261_birth lin3e281_clear lin3e300_plan lin3e374_dates lin3e390_depth lin3e391_column lin3e391_top lin3e420_clock.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e257_jump lin3e390_depth lin3e374_dates lin3e391_column lin3e281_clear lin3e391_top lin3e261_birth lin3e420_clock lin3e300_plan.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at lin3e227_relay.balanceAt lin3e41_tow.TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
Local Open Scope nat_scope.
Local Opaque top_input lin3e257_gate.outR lin3e257_div.token lin3e257_gate.scaleR.
Definition date592 ka irr D u v :=
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let x:=column_input 3 D fourMode 591 (remB ka irr 24 591) in
 reset_top (D 3) x out.
Lemma third_new d r prev v x :
 reset_top d x (snd (jumpR d r (empty_top prev v) 3))=
 reset_top d x (snd (jumpR d r (markers prev,0%N,None,None) 3)).
Proof. reflexivity. Qed.
Lemma same592 ka irr D u v u' v' :
 date592 ka irr D u v=date592 ka irr D u' v'.
Proof.
 unfold date592,outputB. rewrite !output_top.
 change (visits_up 3 255) with 3. change (visits_up 3 191) with 2.
 rewrite !third_new. reflexivity.
Qed.
