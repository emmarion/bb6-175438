From L3 Require lin3e20_zone lin3e257_budget lin3e257_counts lin3e257_free lin3e257_gate lin3e258_forecast lin3e258_scale lin3e263_rule lin3e263_tick lin3e273_local lin3e283_age lin3e283_scheme lin3e283_test lin3e313_peel lin3e336_rows lin3e340_class lin3e340_linked lin3e343_read lin3e38_up lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e273_local lin3e257_counts lin3e257_free lin3e258_forecast lin3e283_scheme lin3e263_tick lin3e258_scale lin3e263_rule lin3e283_age lin3e313_peel lin3e283_test.
From Coq Require Import String.
From L3 Require Import lin3e340_class lin3e336_rows lin3e42_fast lin3e340_linked lin3e343_read.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque report next_cash lin3e259_origin.incoming lin3e259_origin.recover lin3e261_pay.payment mark.
Lemma double_reset d f h ds e z Q r top s st hi ts :
 let rows:=d::f::h::ds in
 RegA (dP f) -> residues f -> TowD rows -> fixedClass d ->
 TInv rows (s::st::hi::ts) -> Firstd d r (rsOf s) ->
 scheduled rows (s::st::hi::ts) z Q top ->
 fullAt Q=true -> fullAt (age z Q)=true -> canPay rows e z Q r top ->
 mark (Pnx (dP f))
   (stored (report f (over z) (age z Q+1) (next_cash d z (Q+1) (scaleR d r)))).
Proof.
 intros rows R Res D K T F [A [B _]] Full Upper Pay.
 pose proof (proj1 (proj2 D)) as C.
 pose proof (proj2 (proj2 D)) as D1.
 pose proof (proj1 (proj2 D1)) as C1.
 pose proof (proj2 (proj2 (proj2 C))) as K1.
 pose proof (proj2 (proj2 T)) as T1.
 destruct (link_exists _ _ _ _ _ _ C T) as [u I0].
 pose proof (initial_first _ _ _ _ _ C I0) as F1.
 destruct (link_exists _ _ _ _ _ _ C1 T1) as [v I1].
 pose proof (summary_at _ _ _ _ z _ _ (proj1 D) K (proj1 I0) F A) as [W _].
 pose proof (summary_at _ _ _ _ (over z) _ _ (proj1 D1) K1 (proj1 I1) F1 B) as [Y _].
 change (payable d r (report d z Q r) /\
    if fullAt Q then lost z<=Q/4 /\ canPay (f::h::ds) e (over z) (age z Q)
       (forecast d r (report d z Q r)) top else True) in Pay.
 rewrite Full,W in Pay. destruct Pay as [P [_ P1]].
 destruct (read_after _ _ _ _ _ z _ (proj1 D) K C (proj1 T) F (proj1 I0) A P Full)
   as [E [_ J]].
 rewrite J. rewrite E in P1.
 assert (P2:payable f u (brief st)) by (rewrite <-Y;exact (proj1 P1)).
 pose proof (proj1 (proj2 (read_after _ _ _ _ _ (over z) _ (proj1 D1) K1 C1
    (proj1 T1) F1 (proj1 I1) B P2 Upper))) as Eq.
 rewrite Eq.
 destruct (full_form _ _ _ B Upper) as (rs & G & g & gf & ->).
 pose proof (proj2 (scalar_room f _ u (proj1 D1) (proj1 T1) F1) (proj1 P2)) as Room.
 unfold stored.
 exact (paid_mark f h rs G g gf v u R Res (proj1 D1) (proj1 T1) (proj1 I1) F1 Room).
Qed.
