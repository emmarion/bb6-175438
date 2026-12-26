From BusyCoq Require TM.
From L3 Require lin3e13_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e526_path lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e700_space lin3b2_rle lin3e221_blocks lin3e223_token lin3e91_chain lin3e712_rest lin3e787_shift lin3e787_stop lin3e787_first lin3e787_after lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque previousGaps afterFirst.
Definition pairSite n q rear mode dst :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let out:=den (trailRuns (previousGaps ka q) rear) 0inf in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 afterFirst n false k d w (Lres (S n) (Fb1R (S n))) out mode dst.
Theorem reach_pair n Q rear c mode :
 let ka:=level n in let j:=20+8*(Q+2) in let d:=3+2*(Q+2) in
 partialSpace n Q -> stopSpec ka j d mode -> enables ka j d ->
 beforeShift n Q rear c -> exists dst,c -[tm]->+ dst /\ pairSite n Q rear mode dst.
Proof.
 intros ka j d (L & Count & F) Test B (A & s & m & Bs & a & R & C & G & Ge & Gap & ->).
 fold ka in L,F,A,C,Gap.
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 assert (H:i0K ka+4<=firstIndex false k).
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 assert (E:nextEight b=firstIndex false k) by (unfold nextEight,b,i,firstIndex,k,origin;lia).
 assert (D:twoExtra u=d) by (unfold twoExtra,u,t,d;lia).
 assert (J:j=nextEight b) by (unfold j,nextEight,b,i;lia).
 rewrite J,<-D in B,Test.
 rewrite E in Test.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a-2)) _) in Gap.
 destruct (place_first n false k _ b u (Lres (S n) Fb) _ s m (repeat Tp (S (N.to_nat (a-2)))) Bs _
    H E Count F (le_n _) A B C eq_refl G Gap)
   as (Bound & mid & Run & Placed).
 rewrite E in Bound,Placed,B.
 destruct (run_after_first n false k _ (twoExtra u) _ _ _ _ mode ltac:(fold ka;lia) Count F (le_n _)
   Test B Bound Placed) as (dst & Move & End).
 exists dst. split.
 - refine (progress_evstep_trans _ _ _ _ _ Move).
   unfold Walk,freeLeft. fold ka i t k. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Run.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a-2))) [] (den R 0inf)) as V.
   rewrite app_nil_r in V. rewrite V in Run.
   replace (N.to_nat a) with (S (S (N.to_nat (a-2)))) by lia. exact Run.
 - split;[exact A|]. exists s,m. split;[exact C|]. fold ka k d. rewrite <-D. exact (conj Bound End).
Qed.
