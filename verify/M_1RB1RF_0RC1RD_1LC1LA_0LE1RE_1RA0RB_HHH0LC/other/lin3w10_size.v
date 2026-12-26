From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e714_train lin3f10_guard lin3f27_fold lin3f27_link lin3h05_origin lin3h92_meter lin3h94_tail lin3i42_link lin3i49_form lin3v05_band lin3v05_front lin3v06_grow lin3v11_tierows lin3v20_lfour lin3w03_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e368_origin lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeFour := lin3v20_lfour.qeFour.
Local Notation turnsO n := (lin3h94_tail.turnsLeftO true (S n) (lin3v20_lfour.fourH n)).
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Lemma cntO_bounds m : 46*4^(m+2)<=6*cntA m true+3*m+28 /\ 6*cntA m true+3*m+19<=46*4^(m+2).
Proof.
 pose proof (lin3v05_front.cnt_closed m) as H. pose proof (Nat.pow_nonzero 4 (m+2) ltac:(lia)) as P.
 unfold cntA in *. revert H P. generalize (lin3e137_cnt.kL m) (4^(m+2)). intros a b. destruct (Nat.even m);intros;lia.
Qed.
Lemma turns_bounds n : let q:=lastTurnL (level n) in 8*q+40<=cntA (S n) true ->
 cntA (S n) true<=2*turnsO n+8*q+41 /\ 2*turnsO n+8*q+39<=cntA (S n) true.
Proof.
 intros q H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO,lin3v20_lfour.fourH. fold q. unfold lin3h05_origin.pairsO.
 change (lin3e368_origin.origin true) with 1.
 revert H. generalize (cntA (S n) true) q. clear. intros c q H.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2) (w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
Lemma qe_four n : qeFour n=8*P0K (level n)+28+turnsO n*(2*P0K (level n)+5)+2*lastTurnL (level n).
Proof.
 unfold lin3v20_lfour.qeFour,lin3v20_lfour.fourT,lin3e227_relay.twoExtra,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1.
 generalize (lastTurnL (level n)) (turnsO n). intros q u. unfold PK. replace (2*P0K (level n)+2+3) with (2*P0K (level n)+5) by lia.
 generalize (u*(2*P0K (level n)+5)) (P0K (level n)). intros. lia.
Qed.
Section Sizes.
Variables (n z:nat).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation T := (dP (profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (turnsO n).
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> t+39+(2*(3+zz)+1)<=8*p+28+v*b+0.
Proof. intros A B C. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Theorem four_floor : F<=u -> T+39+(2*(3+z)+1)<=qeFour n.
Proof.
 intro H. destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_four. pose proof (floor_arith _ _ _ _ _ _ L2 H Hz) as A. revert A.
 generalize (u*(2*P0K k+5)) (lastTurnL k). intros. lia.
Qed.
Lemma low_arith p f v d t : t+3<=f*(2*p+5) -> 2*f+1<=v+4*d -> d<=p -> 2*t+d<=v*(2*p+5)+4*d*(2*p+5).
Proof. intros A B C. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Theorem four_low d : 2*F+1<=u+4*d -> d<=P0K k -> 2*T+(2*(3+z)+1)<=qeFour n+d*(upperP k+3).
Proof.
 intros H D. destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_four. pose proof (low_arith _ _ _ _ _ L2 H D) as A.
 assert (E:d*(upperP k+3)+d=4*d*(2*P0K k+5)).
 { replace (upperP k) with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A E Hz. generalize (d*(upperP k+3)) (4*d*(2*P0K k+5)) (u*(2*P0K k+5)) (lastTurnL k). intros. lia.
Qed.
Lemma high_arith p f v t : f*(2*p+2)<=t -> v<=2*f -> v*(2*p+5)<=2*t+6*f.
Proof. intros A B. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Lemma small_arith p f t : f*(2*p+2)<=t -> 100<=p -> 200*f<=t.
Proof. intros A B. nia. Qed.
Theorem four_high G : u<=2*F -> lastTurnL k<=8*F -> G<=8*T -> qeFour n+G<=16*T /\ qeFour n+G+16<=lin3e714_train.limit (upperP k).
Proof.
 intros H Q HG. destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (high_arith _ _ _ _ L1 H) as A. pose proof (small_arith _ _ _ L1 ltac:(lia)) as B.
 rewrite qe_four. revert Hx F1 Lu A B Q HG Fp.
 generalize (u*(2*P0K k+5)) (lastTurnL k) (lin3e714_train.limit (upperP k)) T F (P0K k). intros. split;lia.
Qed.
End Sizes.
Fixpoint rowsFree (mg:Z) (P:nat) (f:gfront) (ws:list lin3f27_fold.rowD) (fs:list gfront) : Prop :=
 match ws,fs with
 | [],[] => True
 | (d,r,u,m,v)::ws',f'::fs' => dP d=P /\
    (forall lo hi,Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r u m+4<=lin3e714_train.limit (dP d) ->
      lin3i42_link.rowGuardG mg d r u m v f lo hi /\ lin3i42_link.rowFrontG d r u m v f=f') /\ rowsFree (mg+1)%Z (Pnx P) f' ws' fs'
 | _,_ => False
 end.
Theorem rows_all ws : forall fs mg P f lo hi, rowsFree mg P f ws fs -> lin3f27_fold.liftP (length ws) P+39<=lo ->
 hi+lin3f27_fold.rowsGrow ws+4<=lin3e714_train.limit P ->
 lin3v11_tierows.rowsOKG2 mg P f lo hi ws /\ lin3v11_tierows.rowsFrontG2 f ws=List.last fs f.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros fs mg P f lo hi A Lo Hi.
 - destruct fs;[exact (conj I eq_refl)|destruct A].
 - destruct fs as [|f' fs];[destruct A|]. cbn [rowsFree] in A. destruct A as (EP & G & Rest).
   cbn [lin3f27_fold.rowsGrow] in Hi. cbn [length lin3f27_fold.liftP] in Lo.
   pose proof (lin3i49_form.lift_le (length ws) (Pnx P)) as Le. pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   destruct (G (lo+2*length ws) hi) as [Gd Ef];[rewrite EP;lia|rewrite EP;lia|].
   destruct (lin3v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ Gd) as [G2 E2]. rewrite Ef in E2.
   destruct (IH fs (mg+1)%Z (Pnx P) f' lo (hi+lin3f27_link.rowGrow d r u m) Rest Lo ltac:(lia)) as [Ro Rf].
   cbn [lin3v11_tierows.rowsOKG2 lin3v11_tierows.rowsFrontG2]. rewrite E2.
   split;[exact (conj EP (conj G2 Ro))|]. rewrite Rf. destruct fs as [|g fs];[reflexivity|]. exact (lin3w03_size.last_any fs g f' f).
Qed.
Lemma mg_free mg mg' d r u m v f lo hi : lin3f10_guard.rOK mg' -> lin3f10_guard.rOK (mg'+1) ->
 lin3i42_link.rowGuardG mg d r u m v f lo hi -> lin3i42_link.rowGuardG mg' d r u m v f lo hi.
Proof. unfold lin3i42_link.rowGuardG. cbv zeta. intros A B (_ & _ & R). exact (conj A (conj B R)). Qed.
Lemma grow_int d r u m (t M:Z) : (u<=m)%nat -> (Z.of_nat m<=Z.of_nat u+t)%Z -> (Z.of_nat m<=M)%Z ->
 (Z.of_nat (lin3f27_link.rowGrow d r u m)<=M+t*(Z.of_nat (dP d)+3)+3*Z.of_nat (dP d)+10)%Z.
Proof.
 intros L A B. pose proof (lin3v06_grow.row_cap d r u m L) as H.
 pose proof (Nat.div_mod_eq m 2) as E1. pose proof (Nat.div_mod_eq u 2) as E2.
 assert (S:(Z.of_nat ((m-u)*(dP d+3))<=t*(Z.of_nat (dP d)+3))%Z).
 { rewrite Nat2Z.inj_mul,Nat2Z.inj_add. apply Z.mul_le_mono_nonneg_r;lia. }
 revert H E1 E2 S L B. generalize (lin3f27_link.rowGrow d r u m) ((m-u)*(dP d+3)) (m/2) (u/2) (m mod 2) (u mod 2) (t*(Z.of_nat (dP d)+3))%Z (dP d).
 intros. lia.
Qed.
