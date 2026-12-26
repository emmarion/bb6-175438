From L3 Require lin3w26_lean lin3v21_cthree lin3v21_three lin3x75_room lin3v04_gain lin3e722_cap lin3e216_room lin3e213_train lin3e707_token lin3ex4_pass lin3i03_meter lin3h97_link lin3f27_link lin3i08_pass lin3e714_train lin3v08_fold lin3f01_site lin3v09_head lin3w02_s16gen.
From L3 Require lin3e123_chk lin3e134_fast lin3e134_tok lin3e137_cnt lin3e220_choice lin3e220_merge lin3e221_loop lin3e224_class lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e42_fast lin3e478_gen lin3e478_ratio lin3e478_seed lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e722_cap lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_site lin3f01_tight lin3v04_gain lin3v09_head lin3v09_site lin3v21_cthree lin3v21_three lin3w02_s16gen lin3w24_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e134_tok lin3e137_cnt lin3e220_choice lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
From L3 Require Import lin3e93_sweep lin3e220_choice lin3f27_link.
(* lin3xp0_room (copied from work/lin3xo4/scr/room278.v, scratch of stage lin3xo4): ROUTE-FREE.  The room of the lean unit in CrossThree's OWN closing gap g = countM + 3 = gainM,
   at least 128*16^PK cells (gap_huge), against the six-gap that lin3v09_site.roomGuard asks.  Level a variable; NO premise on R beyond the stop itself (chooseStop = CrossThree, so R <= 5).
   No route, meter or trail in the statements: usable for the pinch, the fold and the child. *)
Local Open Scope Z_scope.
Section Room.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (7<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree.
Let g := N.of_nat (countM k (j+2) (S (2+d))+3).
Lemma gap_huge : 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g.
Proof.
 destruct (lin3w26_lean.three_low n K7 Stop) as (Lo & Up). destruct (lin3w26_lean.three_prices n K7) as (_ & Y2 & _ & Ex & Vh & _). cbv zeta in Y2.
 fold k q j d in Lo,Up,Y2,Ex,Vh. assert (K:(3<=k)%nat) by lia. unfold g. change (S (2+d)) with (2+S d)%nat.
 assert (Cap:capK k<=tokJ k (j+2) (2+S d)).
 { apply (proj2 (lin3e134_tok.cross_Y k K (j+2) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex;lia))). rewrite Y2.
   pose proof (lin3w02_s16gen.measured_pos k q). lia. }
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K Vh Cap) as (_ & Eg & _). cbv zeta in Eg.
 destruct (lin3e92_inv.remT_range k K (j+2) (2+S d) ltac:(lia) Ex Cap) as (A1 & _).
 assert (RA:RegA (PK k)) by exact (lin3e42_fast.regA_PL k 0 K). pose proof (lin3e722_cap.og_full _ RA) as OG. cbv zeta in OG.
 rewrite Eg. unfold lin3e220_merge.gainM. rewrite !lin3e123_chk.p4_powz.
 replace (2^(2*Z.of_nat (PK k))) with (4^Z.of_nat (PK k)) by (change 4 with (2^2);rewrite <-Z.pow_mul_r by lia;reflexivity).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK k)) ltac:(lia) ltac:(lia)) as Pp.
 set (A:=4^Z.of_nat (PK k)) in *. set (x:=remT k (j+2) (2+S d)) in *. clear - A1 OG Pp. nia.
Qed.
Theorem room_three : lin3v09_head.exactRoom k (j+2) (S d) g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (j+2) (S d) g).
Proof.
 destruct (lin3w26_lean.three_low n K7 Stop) as (Lo & Up). destruct (lin3w26_lean.three_prices n K7) as (_ & Y2 & _ & Ex & _ & _). cbv zeta in Y2.
 fold k q j d in Lo,Up,Y2,Ex. assert (K:(3<=k)%nat) by lia.
 pose proof (lin3x75_room.refused_token k (j+2) (S d) K ltac:(lia) Ex ltac:(rewrite Y2;lia)) as C.
 rewrite lin3x75_room.cap_small in C. pose proof gap_huge as G.
 unfold lin3v09_head.exactRoom,lin3v21_three.leanGap.
 pose proof (Z.mul_div_le (tokJ k (j+2+2) (S d+2)-14) 3 ltac:(lia)) as D.
 set (w:=(tokJ k (j+2+2) (S d+2)-14)/3) in *.
 pose proof (lin3e213_train.four_pos (PK k)) as F.
 pose proof (lin3e216_room.compare_p4 (P0K k) (PK k) ltac:(unfold PK;lia)) as U.
 assert (F4:4096<=p4 (PK k)).
 { pose proof (lin3e216_room.compare_p4 6 (PK k) ltac:(unfold PK;pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia)));lia)) as V. change (p4 6) with 4096 in V. exact V. }
 assert (Bg:11*p4 (PK k)+64+p4 (P0K k)<=Z.of_N g) by (clear - G F4 U;nia).
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as F0. clear - C D Bg F4 U F0. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
End Room.
