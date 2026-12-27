(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e17_to_f74_low e224_to_e483_uniform e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes
 e252_to_e391_range e27_to_e38_up.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e313_peel.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e258_forecast lin3e259_index lin3e263_age lin3e259_origin lin3e259_linked
 lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e273_local lin3e283_age lin3e283_scheme lin3e283_test lin3e257_peak
 lin3e288_lifts lin3e288_class lin3e288_table lin3e290_funds.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3e313_peel.

Module lin3e313_entry.
Import lin3r_rules lin3r_round lin3b1_jump lin3e9_unit lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked
 lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_rule lin3e230_cost lin3e273_local lin3e283_scheme lin3e257_peak lin3e9_inv lin3e288_lifts
 lin3e288_class lin3e20_zone lin3e290_funds lin3e313_peel lin3e230_enter lin3e277_balance lin3e276_enter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition entered d ds st t r Rt dst :=
 let P:=dP d in
 exists l s n Y, (s<=2*LpN (S P))%N /\ (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z /\
 dst=upAt P l s n Y (denZ P (zoneT (d::ds) (st::t) []) Rt).
Local Opaque thirdGap KR payable forecast betweenD lin3e257_gate.outR.
Theorem enter_next d f ds st hi t z Q r top Rt c :
 let rows:=d::f::ds in
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 regular d -> lin3e288_lifts.gates d ->
 fullAt Q=true -> due_here d z Q r -> entered d (f::ds) st (hi::t) r Rt c ->
 Firstd f (next_cash d z Q r) (rsOf hi) /\
 exists dst, c -[tm]->+ dst /\ entered f ds hi t (next_cash d z Q r) Rt dst.
Proof.
 intros rows L K T R [B X] W G Full Due (l & s & n & Y & S0 & A & ->).
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f st u r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E. unfold next_cash. rewrite (proj2 E).
 split;[exact (initial_first _ _ _ _ _ Ch Init)|].
 assert (Pay:payable d r (brief st)).
 { apply (proj2 (linked_payable d f st r u (proj1 L) (proj1 (proj2 (proj2 L))) Ch
   W G (proj1 T) R (proj1 Init))).
   unfold sizeTest. cbn [fst snd]. rewrite marker_brief,M. exact Due. }
 unfold fullAt in Full. apply Nat.eqb_eq in Full. rewrite Full in C.
 destruct st as [[[rs H] [g|]] [gf|]];try discriminate.
 pose proof (paid_forecast d f rs H g gf hi u r (proj1 L) Ch (proj1 T) R Init Pay) as Z0.
 destruct (paid_child d r rs H g gf s n Y (proj1 L) (proj1 T) R Pay S0 A)
   as (Bs & a & b & _ & _ & M0 & Run).
 destruct (child_arrival d r (length rs) H g gf a b (proj1 (proj2 (proj2 Pay))) M0)
   as [U J].
 set (P:=dP d) in *.
 assert (Size:dP f=Pnx P) by exact (proj1 Ch). fold P in U,J.
 rewrite <-Size in U,J. rewrite <-Z0.
 specialize (Run l (runsZ (Pnx P) (zoneT (f::ds) (hi::t) []) Rt)).
 eexists. split;[exact Run|].
 exists (ls l (btoks Bs)),a,b,(Z.to_N (thirdGap P gf)).
 refine (conj U (conj J _)). rewrite Size. reflexivity.
Qed.
End lin3e313_entry.
