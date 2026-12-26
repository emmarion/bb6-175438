From L3 Require lin3e11_inv lin3e20_zone lin3e223_place lin3e257_budget lin3e257_forget lin3e288_reserve lin3e34_tr lin3e38_fin lin3e504_band lin3e504_hist lin3e504_update lin3e505_clock lin3e505_pay lin3e505_step lin3e525_plan lin3e525_tick lin3e540_touch lin3e544_head lin3e546_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e504_hist lin3e504_update lin3e505_pay lin3e38_fin lin3e223_place lin3e504_band lin3e525_plan lin3e20_zone lin3e546_order lin3e544_head lin3e505_step lin3e505_clock lin3e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition visible (z:list lev) : fields :=
 match z with
 | (gs,a,b)::_ => (length gs-1,last gs 0%N,a,b)
 | [] => (0,0%N,None,None)
 end.
Lemma visible_row P rs G a b t :
 visible (lvOf P (rs,G,a,b)::t)=(length rs,G,a,b).
Proof.
 cbn [visible lvOf]. rewrite app_length,last_last. unfold gapsOf.
 rewrite map_length. cbn [length]. rewrite Nat.add_sub. reflexivity.
Qed.
Lemma root_visible ka Q z :
 rootShape ka Q z -> ordinary Q (visible z).
Proof.
 intros (rs & G & a & b & t & -> & _ & _ & H). rewrite visible_row. exact H.
Qed.
Definition sent ka Q z w :=
 visible w=advance ka Q (visible z) /\
 (phaseR (visible z)=3 -> rich (upperP ka) (snd (fst (fst (visible w))))).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K due.
Lemma root_exit ka Q rs G a b t :
 (6<=ka)%nat ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 lastPaid (upperP ka) (atDate ka Q) rs=exitPay ka Q (length rs) /\
 0<=exitPay ka Q (length rs).
Proof.
 intros K H. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as B. change (length rs<=Q)%nat in B.
 unfold lastPaid,atDate. rewrite <-amount_at. split.
 - pose proof (last_out ka Q _ K B) as X. rewrite <-E in X. exact X.
 - rewrite <-mark_out by exact K. unfold mark. rewrite written_value by lia.
   pose proof (proj1 (older_floor ka (S Q) (length rs) K)).
   pose proof (proj1 (due_band ka 0 K ltac:(lia))). unfold lo2K in *. lia.
Qed.
