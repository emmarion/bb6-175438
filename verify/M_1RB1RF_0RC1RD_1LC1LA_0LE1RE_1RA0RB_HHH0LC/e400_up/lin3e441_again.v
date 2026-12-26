From L3 Require lin3e257_budget lin3e257_counts lin3e257_gate lin3e257_jump lin3e258_forecast lin3e258_scale lin3e259_index lin3e263_rule lin3e263_scheme lin3e263_tick lin3e273_local lin3e283_age lin3e283_scheme lin3e287_orbit lin3e287_single lin3e288_class lin3e288_lifts lin3e290_peak lin3e313_peel lin3e317_one lin3e343_read lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e273_local lin3e257_counts lin3e258_forecast lin3e283_scheme lin3e263_scheme lin3e259_index lin3e263_tick lin3e258_scale lin3e263_rule lin3e283_age lin3e313_peel lin3e288_lifts lin3e317_one lin3e287_orbit lin3e290_peak lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e287_single lin3e343_read.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_forget.atR localNext scaleR payable forecast betweenD outR.
Theorem at_three d e s r u z Q x :
 LvD d -> LvD e -> fixedClass d -> ChD d e ->
 InvLd d s -> Firstd d r (rsOf s) -> betweenD d e s u ->
 dated (source z) Q (brief s) -> clockAt Q=0 ->
 regular d -> lin3e288_lifts.gates d ->
 x=affineAt d r 3 -> due_here d z (Q+3) x ->
 let v:=snd (jumpR d r (brief s) 3) in
 payable d x v /\ forecast d x v=u.
Proof.
 intros D E K J T R B A C W G Eq Due v.
 assert (M:fits_at d (source z) Q r 4).
 { intros _. rewrite Eq in Due. exact Due. }
 pose proof (proj2 (row_maximum d e s r u (source z) Q 4 D E K J T R B A W G) M) as P.
 destruct (orbit d e s r u (source z) Q 3 D E K J T R B A C
   (fun i L=>P i ltac:(lia))) as (t & H & F & Link & Date & Fields).
 change (3/4) with 0 in Link. rewrite affine_zero in Link by exact E.
 pose proof (P 3 (le_n _)) as Pay. cbv zeta in Pay.
 assert (Full:fullAt (Q+3)=true) by (unfold fullAt;rewrite quarter_date by exact C;reflexivity).
 rewrite <-Fields in Pay.
 pose proof (proj1 (single_row _ _ _ _ _ _ _ D K J H F Link Date Pay) Full) as Out.
 unfold v. rewrite jump_exact by exact (proj1 (proj2 D)). rewrite <-Fields,Eq.
 rewrite <-(balance_index d r (brief s) 3 (proj1 (proj2 D))).
 exact (conj Pay Out).
Qed.
Local Opaque next_cash carry_top lin3e300_plan.reset_top.
Theorem after_send d e ds s st t r z Q top x :
 let rows:=d::e::ds in
 TowD rows -> fixedClass d -> TInv rows (s::st::t) ->
 Firstd d r (rsOf s) -> scheduled rows (s::st::t) z Q top ->
 regular d -> lin3e288_lifts.gates d ->
 fullAt Q=true -> due_here d z Q r ->
 x=affineAt d (scaleR d r) 3 -> due_here d z (Q+1+3) x ->
 let v:=snd (jumpR d (scaleR d r) (carry_top d z Q r) 3) in
 payable d x v /\ forecast d x v=scaleR e (next_cash d z Q r).
Proof.
 intros rows D K T F S0 W G A B X Due.
 pose proof (proj1 (proj2 D)) as J.
 destruct (link_exists _ _ _ _ _ _ J T) as [u I0].
 pose proof (proj1 S0) as Date.
 pose proof (proj2 (summary_at d e s u z Q r (proj1 D) K (proj1 I0) F Date)) as U.
 destruct (send_one d e ds s st t z Q r top D K T F S0 W G A B)
    as (_ & Pay & _ & Reset).
 destruct (single_row d e s r u (source z) Q (proj1 D) K J (proj1 T) F (proj1 I0) Date Pay)
    as (_ & post & H & R & Link & Fields).
 rewrite A in Link.
 assert (C:clockAt (Q+1)=0).
 { unfold fullAt in A. apply Nat.eqb_eq in A. unfold clockAt in *.
   rewrite Nat.add_mod by lia. rewrite A. reflexivity. }
 assert (M:brief post=carry_top d z Q r).
 { rewrite Fields,<-Reset. destruct (full_form _ _ _ Date A) as (xs & g & b & f & ->).
   reflexivity. }
 cbv zeta. rewrite U,<-M.
 refine (at_three d e post _ _ z (Q+1) x (proj1 D) (proj1 (proj2 (proj2 D))) K J H R Link _ C W G X Due).
 rewrite Fields. exact (dated_step d _ _ r _ Date).
Qed.
