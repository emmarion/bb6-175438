(* lin3xi3_room: the collision law at a level (a variable, no route named).  rest = blanks behind the short word fzB (2 PK + 2), X = 4^PK, the short word's need = 8 L = 512/3 X^2.
   A register KE (one head digit, residue 0) with rest = 3 mod 4 in X^2 .. 63 X^2 or 65 X^2 .. 127 X^2 crosses BOTH words and leaves as KV with qe + 4 PK + 11 pairs (one more than K1 does).
   Level 209: rest = 96.4 X^2 (MODEL).  Level 90's collideAt is for K1; this is its KE twin, another event: the short word refreezes at its OWN size, not two sizes lower. *)
From L3 Require lin3xi3_band lin3e123_tg lin3e98_frz0 lin3d18_late lin3k_phi lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_place lin3e35_kap lin3e51_wakef lin3e707_cost lin3e707_token lin3e707_train lin3e714_reserve lin3e714_train lin3e77_real lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f15_child lin3v07_zero lin3w58_band lin3w58_life lin3w58_marg lin3w58_tight lin3w59_word lin3w59_bridge lin3i03_meter lin3xi3_cell lin3xi3_marg.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3m2_ahalf lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Definition collideE ka (rest G0:nat) : Prop :=
 let Y:=p4 (upperP ka) in
 forall qe s0, 66<=qe -> qe+4*PK ka+16<=lin3e707_train.ceiling ka -> margin 9 Y KE 1 qe 0 s0 ->
  exists ob len e, lin3i03_meter.StepM s0 ob len e /\
   margin 9 Y KV 1 (qe+4*PK ka+11) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) e /\
   forall X, ob X=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 X.
Definition roomE ka (rest:nat) : Prop := let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in
 rest mod 4=3 /\ ((XX<=Z.of_nat rest<=63*XX)%Z \/ (65*XX<=Z.of_nat rest<=127*XX)%Z).
Theorem collide_KE ka rest G0 : 3<=ka -> roomE ka rest -> lin3f15_child.rearPrice ka G0 -> collideE ka rest G0.
Proof.
 intros K (M4 & RB) (Bc & Wlo & Whi) qe s0 Q66 Qc M.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (EX:(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)=p4 (2*PK ka))%Z) by (rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 cbv zeta in RB. rewrite EX in RB.
 pose proof (lin3xi3_band.coll_of_rest (PK ka) rest ltac:(lia) M4 RB) as TB.
 set (p:=2*PK ka+2) in *. set (P:=upperP ka) in *.
 set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Eg:Z.of_N g1=Z.of_nat rest) by (unfold g1;lia).
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia).
 rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (lin3w59_bridge.bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (SC:forall x,x<=lin3e707_train.ceiling ka -> (BQ x<=p4 (P0K ka))%Z).
 { intros x Hx. apply lin3e707_cost.small_cost;[lia|rewrite Ce;exact Hx]. }
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;unfold P in *;lia).
 assert (C0:(p4 (P0K ka)<=p4 (2*PK ka))%Z) by (apply lin3e216_room.compare_p4;lia).
 assert (L6:forall y,P0K ka<=y -> (p4 (P0K ka)<=Z.of_N (6*LpN y))%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy). lia. }
 destruct (lin3xi3_cell.collB_ok p g1 TB) as (Hp & (Ba & Bb & Bm) & Ee).
 destruct (lin3xi3_cell.collY_eq p g1 TB) as (TY & _).
 assert (ER:(Z.of_N (lin3xi3_cell.collR p g1)=
   Z.of_N (6*LpN (p+1))-Z.of_N (8*LpN p)-2*Z.of_N (lin3xi3_cell.collE p g1)-20)%Z).
 { unfold lin3xi3_cell.collR. lia. }
 assert (E6:(2*Z.of_N (lin3xi3_cell.collE p g1)<=12*Z.of_N (LpN p))%Z).
 { rewrite LpN_eq. destruct Bb as [Bb|(_ & Bb)];lia. }
 assert (L4:(Z.of_N (LpN (p+1))=4*Z.of_N (LpN p)+1)%Z).
 { rewrite !LpN_eq. replace (p+1) with (S p) by lia. cbn [lin3k_phi.Lp]. lia. }
 pose proof (L6 p ltac:(unfold p;lia)) as L6a. pose proof (L6 (p-1) ltac:(unfold p;lia)) as L6b.
 assert (L5:(Z.of_N (LpN p)=4*Z.of_N (LpN (p-1))+1)%Z).
 { rewrite !LpN_eq. replace p with (S (p-1)) at 1 by lia. cbn [lin3k_phi.Lp]. lia. }
 assert (L7:(14<=Z.of_N (LpN p))%Z) by (rewrite LpN_eq;pose proof (lin3d18_late.Lp_ge p);unfold p in *;lia).
 pose proof (SC qe ltac:(lia)) as S3. pose proof (SC (S qe) ltac:(lia)) as S4.
 assert (GX:(BQ qe<=Z.of_N (lin3xi3_cell.collX p g1))%Z).
 { assert (F:(4*Z.of_nat p+12<=Z.of_N (8*LpN p) + 0 /\ Z.of_N g1<=Z.of_N (lin3xi3_cell.collE p g1)+Z.of_N (lin3v07_zero.bnE p)-Z.of_N (8*LpN p))%Z) by (split;[rewrite LpN_eq;pose proof (lin3e98_frz0.frz_room0 p);unfold lin3v07_zero.bnE in *;pose proof (lin3d18_late.Lp_ge p);unfold p in *;lia|lia]).
   assert (F2:(Z.of_N (lin3v07_zero.bnE p)<=Z.of_N (8*LpN p)+4*Z.of_nat p+12)%Z).
   { rewrite LpN_eq. pose proof (lin3e98_frz0.frz_room0 p). unfold lin3v07_zero.bnE. lia. }
   unfold lin3xi3_cell.collX. assert (Pq:(Z.of_nat (4*p+12)<=p4 (2*PK ka))%Z).
   { rewrite <-(Z.mul_1_l (Z.of_nat _)). pose proof (lin3e123_tg.pow4_grow (PK ka) ltac:(lia)) as Gw. pose proof (lin3e216_room.compare_p4 (PK ka) (2*PK ka) ltac:(lia)).
     change (2^43)%Z with 8796093022208%Z in Gw.
     assert (Gz:((Z.of_nat (PK ka)+2)*1<=(Z.of_nat (PK ka)+2)^4)%Z).
     { replace ((Z.of_nat (PK ka)+2)^4)%Z with ((Z.of_nat (PK ka)+2)*((Z.of_nat (PK ka)+2)*(Z.of_nat (PK ka)+2)*(Z.of_nat (PK ka)+2)))%Z by ring.
       apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
     unfold p in *. lia. }
   lia. }
 assert (TR:(BQ (S qe+p)<=Z.of_N (lin3xi3_cell.collR p g1))%Z).
 { pose proof (SC (S qe+p) ltac:(unfold p in *;lia)) as S1. rewrite ER. lia. }
 assert (EBz:Z.of_N (g2-lin3v07_zero.bnE (p+1))=Z.of_N (N.of_nat G0-lin3e51_wakef.bneed (p+1))) by (rewrite EB;reflexivity).
 pose proof (SC (S qe+p+2+(p+1)) ltac:(unfold p in *;lia)) as S2.
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. nia. }
 destruct (lin3xi3_marg.coll_word 9 P p qe s0 g1 g2 ltac:(unfold rOK;lia) ltac:(unfold P in *;lia) ltac:(unfold P,p in *;lia)
   Q66 Lim TB Hg2 GX ltac:(lia) TR ltac:(rewrite EBz;lia) M) as (a & V & Ma).
 exists (lin3w58_tight.tightO p g1 g2),(lin3w58_tight.tightL p g1 g2),a.
 split;[exact (lin3xi3_cell.coll_motion _ _ _ _ _ V)|]. split.
 - replace (qe+4*PK ka+11) with (qe+2*p+7) by (unfold p;lia).
   rewrite <-EB. exact Ma.
 - intro X. unfold lin3w58_tight.tightO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia.
   rewrite lin3e77_real.WOv_fzB by (unfold p;lia). reflexivity.
Qed.
