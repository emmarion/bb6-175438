From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e257_budget.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme lin3e221_loop lin3e283_age lin3e257_measured lin3e369_depth lin3e368_opening lin3e374_dates.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterMode := Stamp (established 2 0 1) 0 0.
Definition onClock n l Rt z Q top c :=
 DatedBoth n (branch n) l Rt [lowD (level n) 3] 2 z Q top c.
Lemma date_single n l Rt z Q st c :
 let ka:=level n in let irr:=branch n in
 dated (source z) Q (brief st) ->
 TowerBoth n irr (pairsB irr 2 Q) (indexB irr 2 Q) (waitB irr 2 Q)
   l Rt [root ka 0 0 0] [st] c ->
 onClock n l Rt z Q (brief st) c.
Proof.
 intros ka irr Date (T & Al & H).
 assert (K:3<=ka) by (unfold ka,level;lia).
 refine (enter_both n irr l Rt (ka+5) (ka+6) 3 [] [st] 2 z Q _ c _ _ _).
 - exact (conj (root_ok ka _ _ _ K) (conj I I)).
 - exact (conj Date (conj eq_refl eq_refl)).
 - exact (conj (conj (proj1 T) (conj I I)) (conj Al H)).
Qed.
