From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e258_forecast lin3e259_index lin3e263_age lin3e259_origin lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e273_local lin3e283_age lin3e283_scheme lin3e283_test lin3e257_peak lin3e288_lifts lin3e288_class lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e290_funds.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition due_here d z Q r := (outR d r (countAt (source z) Q)<=dM d)%Z.
Definition next_cash d z Q r := incoming d (clockAt Q) (countAt (source z) Q) r.
Local Opaque outR incoming forecast recover betweenD payable.
Theorem peel_payment d f ds e st hi t z Q r top :
 let rows:=d::f::ds in
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 regular d -> lin3e288_lifts.gates d ->
 (canPay rows e z Q r top <->
  due_here d z Q r /\
  if fullAt Q then lost z<=Q/4 /\
    canPay (f::ds) e (over z) (age z Q) (next_cash d z Q r) top else True).
Proof.
 intros rows L K T R [B X] W G.
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f st u r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E.
 pose proof (linked_payable d f st r u (proj1 L) (proj1 (proj2 (proj2 L))) Ch
   W G (proj1 T) R (proj1 Init)) as P.
 unfold sizeTest in P. cbn [fst snd] in P. rewrite marker_brief,M in P.
 unfold rows,due_here,next_cash. cbn [canPay valueAt].
 rewrite (proj1 E),(proj2 E).
 destruct (fullAt Q) eqn:F.
 - unfold fullAt in F. apply Nat.eqb_eq in F. rewrite F in C.
   assert (A:payable d r (brief st) -> forecast d r (brief st)=u).
   { destruct st as [[[rs H] [g|]] [gf|]];try discriminate.
     exact (paid_forecast d f rs H g gf hi u r (proj1 L) Ch (proj1 T) R Init). }
   split.
   + intros [V Y]. rewrite (A V) in Y. exact (conj (proj1 P V) Y).
   + intros [V Y]. pose proof (proj2 P V) as U. rewrite (A U). exact (conj U Y).
 - exact (both_tests _ _ _ _ P (iff_refl _)).
Qed.
