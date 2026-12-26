From L3 Require lin3e221_loop lin3e257_counts lin3e257_free lin3e257_measured lin3e283_scheme lin3e313_peel lin3e316_place lin3e316_turn lin3e316_wide lin3e343_read lin3e374_dates lin3e38_k2 lin3e38_up lin3e41_tow lin3e465_paid.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e257_counts lin3e257_free lin3e221_loop lin3e283_scheme lin3e316_turn lin3e257_measured lin3e313_peel lin3e38_k2.
From Coq Require Import String.
From L3 Require Import lin3e343_read lin3e374_dates lin3e465_paid lin3e316_place.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque next_cash scheduled rows_at TInv changed lin3e443_wide.ready_prefix.
Theorem saved_payment n irr l Rt v e es A z Q top c low st ts j :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 let rows:=d::e::es in let u:=next_cash d z Q r in
 TowD rows -> wide e -> DatedBoth n irr l Rt rows A z Q top c ->
 List.length low=1 -> rows_at rows z Q r top=low++st::ts ->
 0<j<=List.length (rsOf st) -> place_guard e u j ->
 paid_front e u j (changed e u st j es ts Rt) (behind e es st ts j Rt).
Proof.
 intros ka d r rows u D W [S0 T] Len Eq B G.
 destruct low as [|s [|a t]];try discriminate Len.
 fold ka r in S0,T. rewrite Eq in S0,T.
 pose proof (proj1 (proj2 D)) as C.
 destruct (link_exists d e es s st ts C (proj1 T)) as [b Link].
 pose proof (initial_first _ _ _ _ _ C Link) as F.
 pose proof (proj2 (summary_at d e s b z Q r (proj1 D)
    (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 Link)
    (proj2 (proj1 (proj2 T))) (proj1 S0))) as I0.
 fold u in I0. rewrite <-I0 in F.
 exact (keep_payment e st u j es ts Rt (proj1 (proj2 (proj2 D)))
    (proj2 (proj2 (proj2 C))) W (proj1 (proj2 (proj2 (proj1 T)))) F B G).
Qed.
