(* lin3xe0_num: THE LATE LEAN PLACE, NUMBERS, level a variable.
   Y = Yq k i j is the amount behind a trail token t = tokJ k i j whose closing gap is 6 L_PK.  With a = 2^pK k, X = 4^PK = 16 a^4:
   df = 4 (t-14)/3 + 12 - 6 L_PK is the room deficit of the lean place at the top depth K = PK-1.
   lateEdge (two linear tests on Y against a) gives every number premise of lin3xd2_trunc.e33_late:
   the window at contact level K-1, the parity, and a big closing gap 6 L_K - 4 df + 12. *)
From L3 Require lin3xe0_num lin3s7_blk lin3e123_chk lin3e35_hcr lin3m2_rcfg lin3e108_l1b lin3e0_fastphi lin3e92_crossz lin3w24_room lin3e108_end lin3s6_kd lin3e35_cst lin3k_phi lin3d16_comp lin3d14_kappa lin3d27_death lin3e24_coord.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv3_lwin: THE LATE WINDOW AT ANY DEPTH e0, NUMBERS (twin of lin3xe0_num.late_window, which is e0 = 0 behind lateEdge).
   t = tokJ k i j, d = (t-14)/3, df = 4 d + 12 - 6 L_PK.  The second token dies at marker L = PK-2-e0.
   lateWin is the window itself (no algebra in R): Kd L + Tthr L <= df <= UKg L, the closing gap behind it at least X0 = p4 P0K, the extra marker 3 df - 12 at least X0, and L above P0K (the dead train of L markers is read by the register). *)
Definition dfOf k (t:Z) : Z := 4*((t-14)/3)+12-Z.of_N (L6K k).
Definition lateWin k (e0:nat) (t:Z) : Prop := let df:=dfOf k t in let L:=(PK k-2-e0)%nat in
 (e0<P0K k)%nat /\ Kd L+lin3d16_comp.Tthr L<=df<=UKg L /\ p4 (P0K k)+12<=3*df /\ 4*df+p4 (P0K k)<=6*Z.of_N (LpN (PK k-1))+12.
Lemma LpN_le n m : (n<=m)%nat -> 3*Z.of_N (LpN n)+1<=3*Z.of_N (LpN m)+1.
Proof. intro H. rewrite <-!lin3e35_hcr.pow4_L. apply Z.pow_le_mono_r;lia. Qed.
Lemma LpN_odd n : exists v,Z.of_N (LpN (S n))=2*v+1.
Proof. exists (2*Z.of_N (LpN n)). rewrite lin3s7_blk.LpN_S. lia. Qed.
Section Num.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
Theorem late_windowE i j e0 : (2<=j)%nat -> expOK i j -> lateWin k e0 (tokJ k i j) ->
 let t:=tokJ k i j in let d:=(t-14)/3 in let L:=(PK k-2-e0)%nat in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN (PK k-1))-4*df+12 in
 3*d=t-14 /\
 Kd L+Tthr L<=df /\ df<=UKg L /\ Z.even (Kd L-df)=true /\
 (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
 6*p4 (PK k)<t /\ (3*df-12) mod 4=2 /\ (e0+3<=PK k)%nat /\ (P0K k<L)%nat.
Proof.
 intros J E (E0 & (W1 & W2) & W3 & W4) t d L df g.
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr. unfold dfOf in *. fold t d in W1,W2,W3,W4. fold L df in W1,W2,W3,W4.
 assert (PKe:(PK k=2*P0K k+2)%nat) by reflexivity.
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k ltac:(lia)))) as P0p.
 assert (Sb:Z.of_N (L6K k)=8*p4 (PK k)-2).
 { pose proof (lin3w24_room.six_value k) as Sx. rewrite (lin3xe0_num.p4PK k) by exact K7. lia. }
 assert (L1:(1<=L)%nat) by (unfold L;lia).
 assert (ML:3*Z.of_N (LpN L)+1<=3*Z.of_N (LpN (PK k))+1) by (apply LpN_le;unfold L;lia).
 assert (P4:3*Z.of_N (LpN (PK k-1))+1=p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. f_equal. unfold PK. lia. }
 assert (P4b:3*Z.of_N (LpN (PK k))+1=4*p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (lin3e108_end.UKg_gen L L1) as Ug. assert (Uu:UKg L<=8*Z.of_N (LpN L)) by (rewrite Ug;lia).
 destruct (Kd_mod4 L) as (x & Kx).
 destruct (LpN_odd (PK k-1)) as (v & Ev). replace (S (PK k-1))%nat with (PK k) in Ev by (unfold PK;lia).
 destruct (LpN_odd (PK k-2)) as (l & El). replace (S (PK k-2)) with (PK k-1)%nat in El by (unfold PK;lia).
 assert (L6:Z.of_N (L6K k)=6*Z.of_N (LpN (PK k))).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (lin3xe0_num.p4PK k K7) as Q. clear -Sx P4b Q. lia. }
 split;[exact D|]. split;[exact W1|]. split;[exact W2|].
 split. { apply Z.even_spec. exists (2*x-2*d-6+6*v+3). unfold df. lia. }
 split;[lia|]. split;[lia|]. split.
 { unfold g. rewrite El. replace (6*(2*l+1)-4*df+12) with (2+(3*l+4-df)*4) by ring. rewrite Z.mod_add by lia. reflexivity. }
 split;[unfold df in W3;lia|]. split.
 { replace (3*df-12) with (2+(3*d-9*v+1)*4) by (unfold df;lia). rewrite Z.mod_add by lia. reflexivity. }
 split;[unfold PK;lia|unfold L;lia].
Qed.
End Num.
