From L3 Require lin3e221_loop lin3e255_base lin3e255_tick lin3e259_block lin3e261_extend lin3e263_age lin3e263_rule lin3e263_scheme lin3e38_k2 lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme lin3e263_rule lin3e261_extend lin3e255_base lin3e259_block lin3e221_loop lin3e38_k2.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition LiveInv n N l Rt ds A h skip Q top c :=
 let mode:=established A h skip in
 let ss:=buildAt ds mode Q (currentR (level n) A Q) top in
 timed ds ss mode Q top /\
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c.
Local Opaque buildAt timed TInv lin3e228_free.Aligned lin3e227_relay.balanceAt.
Lemma enter_live n N l Rt a b w tail ss A h skip Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in
 TowD ds -> timed ds ss (established A h skip) Q top ->
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c ->
 LiveInv n N l Rt ds A h skip Q top c.
Proof.
 intros ka ds D X U. destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 unfold LiveInv. fold ka.
 pose proof (build_correct (root ka a b w) tail s t (established A h skip) Q (currentR ka A Q)
    top D (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 U) (proj2 (proj1 (proj2 U))) X) as E.
 fold ds in E. rewrite E. exact (conj X U).
Qed.
Lemma extra_tower n N k i t l Rt ds ss e mode Q top c :
 let larger:=ds++extra ds e mode Q in
 TowD larger -> timed ds ss mode Q top ->
 TowerAt n N k i t l Rt ds ss c ->
 TowD ds /\ TowerAt n N k i t l Rt larger ss c.
Proof.
 cbv zeta. destruct (extra_cases ds e mode Q) as [E|E];rewrite E.
 - rewrite app_nil_r. intros D _ T. exact (conj D T).
 - intros D X (T & F & R).
   destruct (spare_class _ _ e (timed_length _ _ _ _ _ X) T) as [T' W].
   split;[exact (old_classes _ _ D)|].
   split;[exact T'|]. split;[exact F|]. rewrite W. exact R.
Qed.
