From L3 Require lin3e137_cnt lin3e221_loop lin3e35_kap lin3e671_law lin3e699_guard lin3e83_law lin3v05_band lin3v05_front lin3v05_step lin3v06_dates.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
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
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Transparent pK.
Lemma level_system n z :
 level n=z+7 ->
 let k:=level n in let p:=Z.of_nat (P0K k) in let F:=Z.of_nat (4^(5+z)) in
 let C:=Z.of_nat (rootDate k) in let q:=Z.of_nat (lastTurn k) in let c:=Z.of_nat (cntA (S n) false) in
 let zz:=Z.of_nat z in
 (3*p+11=368*F /\ 1024*(zz+1)<=F /\
  73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p /\ 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) /\
  35991*(q+1)+1000*(2*(zz+7)+129)<1000*p /\ 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) /\
  184*F<=6*c+3*(zz+4)+22 /\ 6*c+3*(zz+4)+19<=184*F)%Z.
Proof.
 intro K. cbv zeta. assert (K7:7<=level n) by lia.
 pose proof (lin3v06_dates.root_hi (level n) K7) as RH. pose proof (lin3v06_dates.root_lo (level n) K7) as RL.
 pose proof (lin3v06_dates.turn_hi (level n) K7) as TH. pose proof (lin3v06_dates.turn_lo (level n) K7) as TL.
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 pose proof (lin3v06_dates.pow4_lin (level n) K7) as PL4.
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 assert (EN:S n+2=S (5+z)) by (unfold level in K;lia).
 rewrite EN,Nat.pow_succ_r' in C1,C2.
 pose proof (Nat2Z.inj_pow 4 (level n)) as EP. change (Z.of_nat 4) with 4%Z in EP. rewrite <-EP in PL4. clear EP.
 assert (E4:4^level n=16*4^(5+z)).
 { rewrite K. replace (z+7) with (2+(5+z)) by lia. rewrite Nat.pow_add_r. reflexivity. }
 rewrite E4 in PP,PL4. unfold pK in RH,RL,TH,TL.
 assert (EK:Z.of_nat (level n)=(Z.of_nat z+7)%Z) by lia.
 assert (EM:Z.of_nat (S n)=(Z.of_nat z+4)%Z) by (unfold level in K;lia).
 revert RH RL TH TL PP PL4 C1 C2 EM EK.
 generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),(S n),(level n).
 intros p F C q c m k. intros. lia.
Qed.
Theorem coarse_root n z : level n=z+7 -> lin3v05_step.rootBand n z.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S.
 unfold lin3v05_step.rootBand. cbv zeta. rewrite K at 2.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_turn n z :
 level n=z+7 ->
 let k:=level n in
 2*4^(5+z)+8*lastTurn k+60<=cntA (S n) false /\ rootDate k<=lastTurn k /\
 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem dates_digits n z :
 level n=z+7 ->
 let k:=level n in let F:=4^(5+z) in
 331*F<=100*rootDate k /\ 100*rootDate k<=332*F /\ 340*F<=100*lastTurn k /\ 1000*lastTurn k<=3412*F.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_grow n z : level n=z+7 -> lin3v05_step.growCap n z -> lin3v05_front.coarseW n z.
Proof.
 intros K G. destruct (coarse_root n z K) as [R1 R2]. destruct (coarse_turn n z K) as (_ & Cq & Cn).
 unfold lin3v05_front.coarseW. cbv zeta. split;[exact R1|]. split;[exact R2|]. split;[exact Cq|]. split;[exact Cn|exact G].
Qed.
