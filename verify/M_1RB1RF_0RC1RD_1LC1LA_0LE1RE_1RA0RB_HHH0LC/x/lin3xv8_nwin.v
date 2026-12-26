From L3 Require lin3xe0_num lin3s7_blk lin3e123_chk lin3e35_hcr lin3m2_rcfg lin3e108_l1b lin3e0_fastphi lin3e92_crossz lin3w24_room lin3e108_end lin3s6_kd lin3e35_cst lin3k_phi lin3d16_comp lin3d14_kappa lin3d27_death lin3e24_coord lin3xv8_fall lin3xv3_lwin.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3xv8_fall lin3xv3_lwin lin3e24_law.
Local Notation LpF := lin3e0_fastphi.LpF.
(* lin3xv8_nwin: THE NESTED LATE WINDOW, ONE NESTED STEP (the first case of the nesting depth), NUMBERS.
   t = tokJ k i j, df = dfOf k t.  First step: the second token dies at marker L1 = PK-2-e0 (window of lin3xv3_lwin) but its pay 4 df - 12 exceeds
   the next gap H1 = 6 L_(PK-1): the third climber stands with deficit d2 = 4 df - 12 - H1 > 0 at level L1, falls e1 levels and dies at marker L2 = L1-e1,
   paying 4 d2 - 12 out of H2 = 6 L_(PK-2): d3 = 4 d2 - 12 - H2 <= 0.  The reading premises: the two extra markers and the closing gap -d3 are at least X0. *)
Definition nestWin k (e0 e1:nat) (t:Z) : Prop :=
 let df:=dfOf k t in let L1:=(PK k-2-e0)%nat in let L2:=(L1-e1)%nat in
 let d2:=4*df-12-6*Z.of_N (LpN (PK k-1)) in let d3:=4*d2-12-6*Z.of_N (LpN (PK k-2)) in
 (e0<P0K k)%nat /\ (P0K k+e1<L1)%nat /\
 Kd L1+Tthr L1<=df<=UKg L1 /\ d2<=UKg L1 /\ Kd L2+Tthr L2<=d2 /\ (e1=0%nat \/ d2<=UKg L2) /\
 p4 (P0K k)+12<=3*df /\ p4 (P0K k)+12<=3*d2 /\ p4 (P0K k)<=-d3.
Definition nestBs k (e0 e1:nat) (t:Z) : list N :=
 let df:=dfOf k t in let L1:=(PK k-2-e0)%nat in let L2:=(L1-e1)%nat in let d2:=4*df-12-6*Z.of_N (LpN (PK k-1)) in
 (Z.to_N (3*d2-10)::frB L2 e1)++Z.to_N (3*df-10)::frB L1 (S e0).
Definition nestGap k (t:Z) : N :=
 let df:=dfOf k t in let d2:=4*df-12-6*Z.of_N (LpN (PK k-1)) in Z.to_N (-(4*d2-12-6*Z.of_N (LpN (PK k-2)))).
Lemma nest_dec k e0 e1 t : nestWin k e0 e1 t \/ ~nestWin k e0 e1 t.
Proof.
 unfold nestWin. cbv zeta.
 repeat apply Decidable.dec_and;try apply Nat.lt_decidable;try apply Z.le_decidable.
 apply Decidable.dec_or;[apply Nat.eq_decidable|apply Z.le_decidable].
Qed.
Section Num.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
Theorem nest_windowE i j e0 e1 : (2<=j)%nat -> expOK i j -> nestWin k e0 e1 (tokJ k i j) ->
 let t:=tokJ k i j in let d:=(t-14)/3 in let df:=4*d+12-Z.of_N (L6K k) in
 let L1:=(PK k-2-e0)%nat in let L2:=(L1-e1)%nat in
 let d2:=4*df-12-6*Z.of_N (LpN (PK k-1)) in let d3:=4*d2-12-6*Z.of_N (LpN (PK k-2)) in
 3*d=t-14 /\ 0<=df<=UKg (PK k-1) /\
 Fall (PK k-1) df [(6*LpF (PK k-1))%N;(6*LpF (PK k-2))%N] (nestBs k e0 e1 t) L2 (nestGap k t) [] /\
 (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (3*df-12) mod 4=2 /\
 (p4 (P0K k)<=3*d2-12<=64*p4 (PK k)) /\ (3*d2-12) mod 4=2 /\
 (p4 (P0K k)<=-d3<=64*p4 (PK k)) /\ (-d3) mod 4=2 /\ Z.of_N (nestGap k t)=-d3 /\
 6*p4 (PK k)<t /\ (P0K k<L2)%nat /\ (L2+e1+S e0=PK k-1)%nat.
Proof.
 intros J E W t d df L1 L2 d2 d3.
 pose proof (late_windowE k K7) as _.
 unfold nestWin,dfOf in W. fold t d in W. fold df L1 L2 in W. fold d2 in W. fold d3 in W.
 destruct W as (E0 & Lb & (W1 & W2) & W3 & W4 & W5 & W6 & W7 & W8).
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr.
 assert (PKe:(PK k=2*P0K k+2)%nat) by reflexivity.
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k ltac:(lia)))) as P0p.
 assert (P4:3*Z.of_N (LpN (PK k-1))+1=p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. f_equal. unfold PK. lia. }
 assert (P4b:3*Z.of_N (LpN (PK k))+1=4*p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 assert (P4c:4*(3*Z.of_N (LpN (PK k-2))+1)=p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. replace (Z.of_nat (PK k)) with (Z.succ (Z.of_nat (S (PK k-2)))) by (unfold PK;lia). rewrite Z.pow_succ_r by lia. ring. }
 assert (L6:Z.of_N (L6K k)=6*Z.of_N (LpN (PK k))).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (lin3xe0_num.p4PK k K7) as Q. clear -Sx P4b Q. lia. }
 assert (L1p:(1<=L1)%nat) by lia. assert (L2p:(1<=L2)%nat) by lia.
 pose proof (lin3e108_end.UKg_gen L1 L1p) as Ug. assert (Uu:UKg L1<=8*Z.of_N (LpN L1)) by (rewrite Ug;lia).
 assert (ML:3*Z.of_N (LpN L1)+1<=3*Z.of_N (LpN (PK k-2))+1) by (apply LpN_le;unfold L1;lia).
 pose proof (lin3e108_l1b.UKg_lo L2 L2p) as U2. pose proof (lin3e35_kap.LpN_lin L2) as U2l.
 destruct (LpN_odd (PK k-1)) as (v & Ev). replace (S (PK k-1))%nat with (PK k) in Ev by (unfold PK;lia).
 destruct (LpN_odd (PK k-2)) as (l & El). replace (S (PK k-2)) with (PK k-1)%nat in El by (unfold PK;lia).
 destruct (LpN_odd (PK k-3)) as (l3 & El3). replace (S (PK k-3)) with (PK k-2)%nat in El3 by (unfold PK;lia).
 assert (Dm:df mod 4=2).
 { replace df with (2+(d-3*v+1)*4) by (unfold df;lia). rewrite Z.mod_add by lia. reflexivity. }
 assert (D2m:d2 mod 4=2).
 { replace d2 with (2+(df-3*l-5)*4) by (unfold d2;lia). rewrite Z.mod_add by lia. reflexivity. }
 assert (D3m:(-d3) mod 4=2).
 { replace (-d3) with (2+(3*l3-d2+4)*4) by (unfold d3;lia). rewrite Z.mod_add by lia. reflexivity. }
 assert (Ev1:Z.even df=true) by (apply Z.even_spec;exists (df/4*2+1);pose proof (Z.div_mod df 4 ltac:(lia));lia).
 assert (Ev2:Z.even d2=true) by (apply Z.even_spec;exists (d2/4*2+1);pose proof (Z.div_mod d2 4 ltac:(lia));lia).
 assert (H1e:Z.of_N (6*LpF (PK k-1))=6*Z.of_N (LpN (PK k-1))) by (rewrite N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
 assert (H2e:Z.of_N (6*LpF (PK k-2))=6*Z.of_N (LpN (PK k-2))) by (rewrite N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
 assert (Ng:Z.of_N (nestGap k t)=-d3).
 { unfold nestGap,dfOf. fold d df. fold d2. fold d3. lia. }
 assert (Mo:UKg L1<=UKg (PK k-1)) by (replace (PK k-1)%nat with (L1+S e0)%nat by (unfold L1;lia);apply UKg_le;lia).
 split;[exact D|]. split;[lia|]. split.
 - unfold nestBs,dfOf. fold d df L1 L2 d2.
   replace (PK k-1)%nat with (L1+S e0)%nat at 1 by (unfold L1;lia).
   apply F_step;[exact L1p|exact W1|right;exact W2|exact Ev1|rewrite H1e;fold d2;exact W3|].
   rewrite H1e. fold d2.
   replace L1 with (L2+e1)%nat at 1 by (unfold L2;lia).
   change ((Z.to_N (3*d2-10)::frB L2 e1)) with ([]++Z.to_N (3*d2-10)::frB L2 e1).
   apply F_step;[exact L2p|exact W4|destruct W5 as [W5|W5];[left;exact W5|right;exact W5]|exact Ev2|rewrite H2e;fold d3;lia|].
   rewrite H2e. fold d3. apply F_stop;[exact L2p|lia|exact Ng].
 - split;[lia|]. split.
   { replace (3*df-12) with (2+(3*(df/4)-2)*4) by (pose proof (Z.div_mod df 4 ltac:(lia));lia). rewrite Z.mod_add by lia. reflexivity. }
   split;[lia|]. split.
   { replace (3*d2-12) with (2+(3*(d2/4)-2)*4) by (pose proof (Z.div_mod d2 4 ltac:(lia));lia). rewrite Z.mod_add by lia. reflexivity. }
   split;[unfold d3;lia|]. split;[exact D3m|]. split;[exact Ng|]. split;[unfold df in W6;lia|]. split;[lia|unfold L2,L1;lia].
Qed.
End Num.
