From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e259_index lin3e41_tow lin3e505_clock lin3e525_pass lin3e544_head lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h15_e525_root lin3h17_e546_gate lin3x03_pay lin3x03_u_e546_all lin3x03_u_e595_bills.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e259_index lin3e223_place lin3e20_zone lin3e544_head lin3e505_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e544_head.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e525_pass.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e505_clock lin3e525_pass lin3e255_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_e504_class lin3h15_e525_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e259_index lin3h15_e505_clock lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem last_tick ka Q v (z t:list lev) :
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v -> call ka Q v z t ->
 ordinary (S Q) (advance ka Q v) /\ fundsAt ka (S Q) (advance ka Q v) /\
 bills ka Q 1 (line ka Q v z) (line ka (S Q) (advance ka Q v) t).
Proof.
 intros K ML H O B C.
 destruct (lin3x03_u_e595_bills.priced_tick ka Q v z t K ML H O B C) as [F Step]. rewrite amount_at in Step.
 split;[exact (next_ordinary ka Q v O)|]. split;[exact F|].
 exists (line ka (S Q) (advance ka Q v) t). split;[exact Step|reflexivity].
Qed.
Lemma next_solid ka Q m G a b :
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q (m,G,a,b) ->
 lin3e544_head.solid (upperP ka) (writes ka (S Q) (S m)).
Proof.
 intros K ML H O. pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K ML H O) as [L _].
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (proj2 (lin3e544_head.budget_solid (root ka 0 0 0) (due ka Q) (writes ka Q m)
   (conj (lin3e255_tick.root_ok ka 0 0 0 ltac:(lia)) (conj U (lin3e525_pass.lower_tested _ _ _ _ _ U L))))) as S1.
 change (dP (root ka 0 0 0)) with (upperP ka) in S1. rewrite rewrite_row in S1 by assumption. exact S1.
Qed.
End Line.
