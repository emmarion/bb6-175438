From L3 Require lin3e20_zone lin3e212_short lin3e35_kap lin3e38_lvl lin3e41_tow lin3e584_plan lin3e584_row lin3e618_range lin3e684_depth lin3e687_plan lin3e687_row lin3e690_price lin3i18_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Local Notation PL := lin3e38_lvl.PL.
Local Notation affordable := lin3e690_price.affordable.
Lemma top_scale k z : dP (profile k (S z))=4*dP (profile k z)+8.
Proof. rewrite !lin3e684_depth.price_at. replace (4+S z) with (S (4+z)) by lia. cbn [PL]. unfold Pnx. reflexivity. Qed.
Lemma alt_closed k z : altitude k (S z)+3*P0K k=2*dP (profile k (S z))+z+2.
Proof. rewrite lin3e684_depth.price_at. pose proof (lin3e684_depth.altitude_line k (S z)). lia. Qed.
Lemma alt_here k z : altitude k z+3*P0K k=2*dP (profile k z)+z+1.
Proof. rewrite lin3e684_depth.price_at. exact (lin3e684_depth.altitude_line k z). Qed.
Lemma db_closed k z : dbAt k z+3*P0K k+2=dP (profile k (S z))+z.
Proof.
 destruct (lin3e687_plan.touch_prices k z) as [A B]. pose proof (alt_closed k z) as C. pose proof (top_scale k z) as D.
 revert A B C D. generalize (dbAt k z),(altitude k z),(altitude k (S z)),(dP (profile k z)),(dP (profile k (S z))),(P0K k).
 intros. lia.
Qed.
Lemma inner_closed k z (t:bool) u :
 affordable k z t u <-> (dbAt k z+(if t then 20 else 19)<=u /\ u+(if t then 5 else 4)<=altitude k (S z)).
Proof.
 unfold lin3e690_price.affordable,lin3e690_price.lowAt,lin3e690_price.highAt,lin3e618_range.sizeLimit.
 pose proof (lin3i18_cap.alt_low k (S z)) as A. revert A. generalize (altitude k (S z)),(dbAt k z),(P0K k).
 intros a d p A. destruct t;lia.
Qed.
Lemma pk_next k : 1<=k -> PK (S k)=4*PK k+16.
Proof. intro K. unfold PK. rewrite (lin3e212_short.next_scale k K). lia. Qed.
Lemma scale_up k i : 1<=k -> PL (S k) i=PL k (S i)+8*4^i.
Proof.
 intro K. induction i as [|i IH].
 - cbn [PL Nat.pow]. unfold Pnx. rewrite (pk_next k K). lia.
 - change (PL (S k) (S i)) with (Pnx (PL (S k) i)). rewrite IH. change (PL k (S (S i))) with (Pnx (PL k (S i))).
   unfold Pnx. rewrite Nat.pow_succ_r'. lia.
Qed.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof.
 intro K. induction K as [|k K IH].
 - vm_compute. reflexivity.
 - rewrite (lin3e212_short.next_scale k K),Nat.pow_succ_r'. lia.
Qed.
Lemma pl_low k i : 4^i*PK k<=PL k i.
Proof.
 induction i as [|i IH];[cbn [PL Nat.pow];lia|].
 change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx. rewrite Nat.pow_succ_r'.
 rewrite <-Nat.mul_assoc. revert IH. generalize (4^i*PK k),(PL k i). intros. lia.
Qed.
Lemma pl_high k i : PL k i+3<=4^i*(PK k+3).
Proof.
 induction i as [|i IH];[cbn [PL Nat.pow];lia|].
 change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx. rewrite Nat.pow_succ_r'.
 rewrite <-Nat.mul_assoc.
 revert IH. generalize (4^i*(PK k+3)),(PL k i). intros. lia.
Qed.
Lemma top_facts k z :
 k=z+7 ->
 let T:=dP (profile k (S z)) in let F:=4^(5+z) in
 368*F=3*P0K k+11 /\ 1024*(2*P0K k+2)<=T /\ F*(2*P0K k+2)<=T /\ T+3<=F*(2*P0K k+5) /\ z+7<=P0K k /\ 1024<=F /\
 P0K (S k)=4*P0K k+11 /\
 dP (profile (S k) z)=T+2*F /\
 dP (profile (S k) (S z))=4*T+8+8*F /\
 dP (profile (S k) (S (S z)))=16*T+40+32*F.
Proof.
 intros K T F. assert (K1:1<=k) by lia.
 pose proof (p0_pow k K1) as P. replace k with (2+(5+z)) in P at 2 by lia. rewrite Nat.pow_add_r in P.
 change (4^2) with 16 in P. fold F in P.
 assert (FL:1024<=F).
 { unfold F. rewrite Nat.pow_add_r. change (4^5) with 1024. pose proof (Nat.pow_nonzero 4 z ltac:(lia)).
   revert H. generalize (4^z). intros. lia. }
 pose proof (pl_low k (5+z)) as L. pose proof (pl_high k (5+z)) as Hh. fold F in L,Hh.
 assert (ET:T=PL k (5+z)).
 { unfold T. rewrite lin3e684_depth.price_at. reflexivity. }
 rewrite <-ET in L,Hh. unfold PK in L,Hh.
 assert (ZP:z+7<=P0K k).
 { assert (z<4^z) by (apply Nat.pow_gt_lin_r;lia). unfold F in P. rewrite Nat.pow_add_r in P. change (4^5) with 1024 in P.
   revert P H. generalize (4^z),(P0K k). intros. lia. }
 split;[lia|]. split.
 { revert L FL. generalize (2*P0K k+2). intros x L FL. apply Nat.le_trans with (F*x);[|exact L].
   apply Nat.mul_le_mono_r. exact FL. }
 split;[exact L|]. split;[replace (2*P0K k+5) with (2*P0K k+2+3) by lia;exact Hh|]. split;[exact ZP|]. split;[exact FL|].
 split;[exact (lin3e212_short.next_scale k K1)|].
 rewrite !lin3e684_depth.price_at.
 pose proof (scale_up k (4+z) K1) as S1. pose proof (scale_up k (4+S z) K1) as S2. pose proof (scale_up k (4+S (S z)) K1) as S3.
 replace (4+S z) with (5+z) in S2 by lia. replace (4+S (S z)) with (6+z) in S3 by lia.
 replace (4+S z) with (5+z) by lia. replace (4+S (S z)) with (6+z) by lia.
 change (S (5+z)) with (6+z) in S2. change (S (6+z)) with (7+z) in S3.
 assert (E6:PL k (6+z)=4*T+8) by (rewrite ET;change (6+z) with (S (5+z));cbn [PL];unfold Pnx;reflexivity).
 assert (E7:PL k (7+z)=16*T+40) by (change (7+z) with (S (6+z));cbn [PL];rewrite E6;unfold Pnx;lia).
 assert (P4:4*4^(4+z)=F) by (unfold F;change (5+z) with (S (4+z));rewrite Nat.pow_succ_r';reflexivity).
 assert (P6:4^(6+z)=4*F) by (unfold F;change (6+z) with (S (5+z));rewrite Nat.pow_succ_r';reflexivity).
 change (S (4+z)) with (5+z) in S1. rewrite <-ET in S1.
 rewrite S1,S2,S3,E6,E7,P6. fold F. split;[lia|]. split;lia.
Qed.
