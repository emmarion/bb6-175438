From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e82_word lin3e91_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_ind lin3e63_step lin3e112_join lin3e36_res lin3e130_cy lin3e109_gh lin3e109_cst lin3e72_ind lin3e206_single lin3e105_skel lin3e395_join lin3e395_band lin3e404_measure lin3e111_item lin3e406_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem marked_sweep r d m Fb0 n Gx objs R cf P :
 Nat.even m=true -> single m Fb0 n Gx objs R cf ->
 range_mod r d m Fb0 (rrOf (S m + 2) (nnL m) n Gx objs R) P ->
 exists c total, cf -[tm]->+ swCfg m (SwO P 1 c) /\ swForm (SwO P 1 c) /\
 d-9*Z.of_nat P-5<=Z.of_N (aO 1 c) /\
 Z.of_N (aO 1 c)<=initial_width m Fb0+12*Z.of_nat P+65544*p4 P+7 /\
 total mod 4=r /\
 Z.of_N (aO 1 c)=initial_width m Fb0+total+p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros Em (Hn1 & HI) (its & hh & If & Err & HS & Hh & HP & H1 & H2 & Hi & Mod).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
  destruct (measured_join m Fb0 n Gx objs R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & Eq & A3).
  fold m0 l ka nn in A1, A2, A3. unfold nnL in Err. rewrite Em in Err. change (rrOf ka nn n Gx objs R = itemsV its 0inf) in Err. rewrite Err in A3.
  set (h := hOf ka nn) in *.
  assert (Hm4 : 0 <= h mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HR : Rep (sEA m Fb0) X (Z.to_N (h mod 4))).
  { unfold Rep, sEA. fold m0 l ka nn. cbv zeta. fold h. split; [intro E0; subst X; discriminate A1|]. split; [exact A1|].
    split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
 destruct (exact_sweep m (sEA m Fb0) _ _ hh P If X (Z.to_N (h mod 4)) (N.to_nat n1)
   HR (sweep_lawCY its _ _ HS) Hh HP H1) as (c1 & RR & B3 & B4 & Cap & Balance).
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) in RR by lia.
 pose proof (measured_width m Fb0 X n1 (h mod 4) A1 (proj1 Hm4) Eq) as Width.
 rewrite Nat2Z.inj_add,Width,p4S' in Cap.
 rewrite Nat2Z.inj_add,Width in Balance.
 exists c1,(Z.of_nat (ilen its)+If). split.
 2: { split;[exact B3|]. split;[clear - H2 B4;lia|]. split;[clear - Cap Hi;lia|].
      split;[exact Mod|clear - Balance;lia]. }
 unfold sEA in RR. cbn [cfgS] in RR. rewrite (endE1 X _ _ _ _ A0 A1), N2Nat.id in RR.
 exact (progress_trans _ _ _ _ A3 RR).
Qed.
