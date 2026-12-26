From L3 Require lin3e257_budget lin3e257_forget lin3e257_measured lin3e27_geo lin3e504_hist lin3e534_land lin3e549_bounds lin3e549_field lin3e551_gap lin3e551_path lin3e551_read lin3e557_fields lin3e578_head.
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
From L3 Require Import lin3e257_budget lin3e257_forget lin3e549_field lin3e257_measured lin3e504_hist lin3e534_land lin3e549_bounds lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_path lin3e551_gap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e551_call.onCall.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e504_hist.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e557_fields lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e551_call.onCall.
Local Open Scope nat_scope.
Local Opaque atR moveR due lin3e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
From L3 Require Import lin3e578_head.
Local Open Scope nat_scope.
Local Opaque core0 lin3e549_fee.fromRow.
Lemma gap_cycle ka u G z w :
 6<=ka -> visible z=(2*S u,G,None,None) -> fundedHead ka w ->
 sight ka (4*S u+4) w=atR (lowD ka 3) 4 (sight ka (4*S u) z) ->
 restoredHead ka u w.
Proof.
 intros K V B E. rewrite (start_sight _ _ _ _ K V) in E.
 destruct (fields_cycle (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G
   ltac:(change (2<=lam2)%Z;unfold lam2;lia) ltac:(lia)) as (_ & _ & A & _).
 rewrite A in E. apply (f_equal (@snd Z fields)) in E.
 cbn [sight cycleInput snd] in E.
 rewrite (core_id (lowD ka 3) ka u eq_refl eq_refl) in E.
 set (v:=core0 ka u) in *.
 exists (paidGap (lowD ka 3) v). split.
 - unfold launch. rewrite (proj1 (markers_four (S (S u)))),E.
   replace (2*S (S u)) with (S (S (S (2*u+1)))) by lia. reflexivity.
 - unfold fundedHead in B. rewrite E in B. cbn [fst snd] in B.
   split;[exact B|]. exact (restored_token (lowD ka 3) v B).
Qed.
Local Transparent atR.
Lemma gap_call k u z w :
 6<=k -> rootCall k u z -> sent k (callDate u) z w -> restoredHead k (S u) w.
Proof.
 intros K T A. pose proof (proj1 (call_fields _ _ _ T)) as X.
 rewrite request_fields in X by exact K.
 assert (B:fundedHead k w) by (apply (proj2 A);rewrite X;reflexivity).
 destruct T as (_ & v & (G & V & _) & E).
 unfold launch in V. rewrite (proj1 (markers_four (S (S u)))) in V.
 pose proof (sight_step _ _ _ _ K A) as Y. rewrite E in Y.
 apply (gap_cycle k (S u) G v w K V B).
 replace (4*S (S u)+4) with (S (callDate u)) by (unfold callDate;lia). exact Y.
Qed.
