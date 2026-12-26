From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e221_loop lin3e255_run lin3e236_push lin3e236_turns lin3e137_cnt lin3e369_depth lin3e228_two lin3r_rules lin3e230_fire lin3e236_back lin3e236_fresh lin3e236_deposit lin3e239_space lin3e375_join lin3e237_affine lin3e237_amount lin3e237_cycle lin3e238_guard lin3e238_cross.
Import ListNotations.
From L3 Require Import lin3e376_space lin3e376_exact lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition savedInput ka i t rs y a h :=
 let u:=last rs 0%Z in let xs:=after3 ka i t rs y in let v:=N.to_nat a in
 let r:=budget3 ka u in
 ready4 ka i t rs y /\
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h /\
 length xs=S (S (length rs)) /\
 last xs 0%Z=next3 ka u /\ (15*(Z.of_N a-6)=give3 ka u)%Z /\
 synced ka (last xs 0%Z) (Z.of_nat (v-2)) /\
 balance3 ka (last xs 0%Z) (Z.of_nat (v-2))=r /\
 allows3 ka r /\ 4100<=h /\ (2*Z.of_nat h<=p4 (even4 ka))%Z /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z.
Theorem save_both n irr k i t l Rt rs y z c :
 let ka:=level n in let xs:=after3 ka i t rs y in
 rs<>[] -> length rs<=30 -> 16*length rs+2*(ka+7)+2+6+8*t<=4*i ->
 front3 ka+5<=z<=front3 ka+front3 ka -> (Z.of_nat y<=120*p4 z)%Z ->
 2*(k+16)<=cntA (S n) irr -> window ka i t 16 ->
 deferred n irr k i t l Rt rs y z c ->
 exists a h dst, savedInput ka i t rs y a h /\
 (p4 z<=3*Z.of_nat h)%Z /\ c -[tm]->+ dst /\
 TowerBoth n irr (k+16) (i+32) (t+8) l (stored3 ka h Rt)
    [root ka 0 0 0] [freshL xs (N.to_nat a)] dst.
Proof.
 intros ka xs R Len Room Z0 Cap J W
    (mid & src & (Len' & _ & _ & Ready) & P & Tower & Delay & Pay & Place).
 pose proof Tower as (_ & Al & I0 & _ & Id & _).
 pose proof (proj2 (proj2 (proj2 (proj2 Ready)))) as Fit.
 assert (I1:thrice nextEight i=i+24) by (unfold thrice,twice,nextEight;lia).
 assert (T1:thrice twoExtra t=t+6) by (unfold thrice,twice,twoExtra;lia).
 rewrite I1,T1 in Fit.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_shrink _ _ _ _ 5 W ltac:(lia) ltac:(lia)) as W5.
 destruct (resume_exact n irr (k+12) (i+24) (t+6) l _ Rt _ src I0 Id
    ltac:(unfold fourMore;lia) (window_tail ka i t 2 3 W5 (le_n _)) Al Fit Place)
   as (a & h & rs' & dst & Big & Low & Paid & Eq & Count & Run & Out).
 rewrite <-I1,<-T1 in Eq,Paid.
 change (rs'=xs) in Eq. subst rs'.
 pose proof (issued_sync ka i t rs y a h K R Ready Paid) as (A & E & X & Sync).
 pose proof (issued_upper ka i t rs y a h K Ready Paid) as Y.
 pose proof (contact_room _ _ _ _ Z0 Cap Low Y) as (H & U).
 pose proof (guard_saved ka i t rs y K R Ready W ltac:(lia) Room) as G.
 exists a,h,dst. split.
 - unfold savedInput. cbv zeta. fold xs. fold xs in E,Sync.
   split;[exact Ready|]. split;[exact Paid|].
   split;[exact (eq_trans Count Len')|]. split;[exact E|]. split;[exact X|].
   split;[replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by lia;exact Sync|].
   split;[rewrite E;exact (previous3 _ _ _ A X)|].
   exact (conj G (conj H (conj U Big))).
 - split;[exact Low|]. split;[exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Pay Run))|].
   replace (k+16) with (fourMore (k+12)) by (unfold fourMore;lia).
   replace (i+32) with (nextEight (i+24)) by (unfold nextEight;lia).
   replace (t+8) with (twoExtra (t+6)) by (unfold twoExtra;lia).
   exact Out.
Qed.
