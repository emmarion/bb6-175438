From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e273_row lin3e259_block lin3e261_extend lin3e223_cycle lin3e221_loop lin3e228_capacity lin3e228_free lin3e228_loop lin3e227_relay lin3e223_place lin3e38_k2 lin3e283_scheme lin3e283_test lin3e137_cnt lin3e369_depth lin3e369_relay lin3e368_origin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma act_both n irr k i t l Rt a b e tail s u ss' c j :
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> acts (root ka a b e) tail (balanceAt ka i t) s u ss' ->
 window ka i t j -> 2*fourMore k<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt ds (s::u) c ->
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l Rt ds ss' dst.
Proof.
 intros ka ds D E W J (T & Al & R).
 destruct (E D T (proj2 Al)) as (T' & (s' & u' & -> & Head) & A).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_both _ _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::u) []) (zoneT ds (s'::u') [])).
 { intros x y _. exact (A (bigToken x y)). }
 destruct (relay_both n irr k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & P & Q & Next).
 exists dst.
 exact (conj (progress_trans _ _ _ _ P Q) (conj T' (conj U Next))).
Qed.
Definition pairsB irr A Q := pairsAt A Q+2*(1-origin irr).
Definition indexB irr A Q := indexAt A Q+3*(1-origin irr).
Definition waitB irr A Q := waitingAt A Q+(1-origin irr).
Definition remB ka irr A Q := balanceAt ka (indexB irr A Q) (waitB irr A Q).
Definition DatedBoth n irr l Rt ds A mode Q top c :=
 let ss:=rows_at ds mode Q (remB (level n) irr A Q) top in
 scheduled ds ss mode Q top /\
 TowerBoth n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l Rt ds ss c.
Local Opaque rows_at scheduled TInv Aligned balanceAt.
Lemma enter_both n irr l Rt a b w tail ss A mode Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in
 TowD ds -> scheduled ds ss mode Q top ->
 TowerBoth n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l Rt ds ss c ->
 DatedBoth n irr l Rt ds A mode Q top c.
Proof.
 intros ka ds D X U. destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 unfold DatedBoth. fold ka.
 pose proof (rows_exact (root ka a b w) tail s t mode Q (remB ka irr A Q)
    top D (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 U) (proj2 (proj1 (proj2 U))) X) as E.
 fold ds in E. rewrite E. exact (conj X U).
Qed.
Lemma extra_both n irr k i t l Rt ds ss e mode Q top c :
 let larger:=ds++appendRow ds e mode Q in
 TowD larger -> scheduled ds ss mode Q top ->
 TowerBoth n irr k i t l Rt ds ss c ->
 TowD ds /\ TowerBoth n irr k i t l Rt larger ss c.
Proof.
 cbv zeta. destruct (append_cases ds e mode Q) as [E|E];rewrite E.
 - rewrite app_nil_r. intros D _ T. exact (conj D T).
 - intros D X (T & F & R).
   destruct (spare_class _ _ e (schedule_length _ _ _ _ _ X) T) as [T' W].
   split;[exact (old_classes _ _ D)|].
   split;[exact T'|]. split;[exact F|]. rewrite W. exact R.
Qed.
