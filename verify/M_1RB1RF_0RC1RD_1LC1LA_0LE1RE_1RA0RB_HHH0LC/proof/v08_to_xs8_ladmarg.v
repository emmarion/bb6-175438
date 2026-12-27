(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e213_to_e220_choice e222_to_e364_carry e229_to_e549_four e232_to_e493_land e252_to_e391_range e259_to_i38_budget e267_to_e581_range
 e26_to_e485_digits e27_to_e28_merge e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e38_to_e772_index e39_to_e365_tight
 e39_to_w08_pow e424_to_e581_prices e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e516_to_e715_compare
 e51_to_e111_item e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill
 e775_law_to_law e775_to_xu2_fall e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life
 f14_to_v04_gain f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows i04_to_v06_grow i05_to_w59_pinchs m1_to_m2_reent v04_band_to_bsite
 v07_to_xb8_zeron v07_to_xs8_lad w45_to_w59_tail w58_to_xs8_ladfold x48_to_xw8b_two.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3v08_word.
Import Individual62 lin3b1_jump lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_wakef lin3e98_real lin3e98_frz0 lin3e126_foldz.
Theorem short_cells ka : 3<=ka -> fzcl (2*PK ka+2)=7*(2*PK ka+2)+10.
Proof.
 intro K. destruct (chP ka K) as (_ & K1 & _). set (p:=2*PK ka+2).
 assert (E:kapG 1 (S p)=(N.of_nat (S p)-1)%N).
 { replace (S p) with (2*PK ka+3) by (unfold p;lia). exact K1. }
 pose proof (LpN_lin p) as D.
 change (kapG 1 (1+p)=(N.of_nat (S p)-1)%N) in E.
 rewrite kapG_split in E by lia.
 change (1+kapG 2 p=N.of_nat (S p)-1)%N in E.
 rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. rewrite fzcl_eq. lia.
Qed.
Local Open Scope Z_scope.
Theorem short_word_cost ka :
 (3<=ka)%nat ->
 let p:=(2*PK ka+2)%nat in let XX:=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka) in
 (N.of_nat (fzcl p)<=?8*LpF (p-1)+4*N.of_nat p+12)%N=true /\
 0<=Z.of_N (bneedG p)<=43*XX /\ Z.of_N (bneedG p) mod 4=0 /\
 0<=Z.of_N (lin3v07_zero.bnE p)<=171*XX /\ Z.of_N (lin3v07_zero.bnE p) mod 4=0.
Proof.
 intros K p XX.
 pose proof (short_cells ka K) as C. fold p in C.
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 assert (Md:exists z,Z.of_nat (PK ka)=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). lia. }
 destruct Md as [z Md].
 pose proof (pow4_L (p-1)) as L1. pose proof (pow4_L p) as L2.
 replace (Z.of_nat (S (p-1))) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+2) in L1 by (unfold p;lia).
 replace (Z.of_nat (S p)) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+3) in L2 by (unfold p;lia).
 rewrite !Z.pow_add_r in L1,L2 by (clear - Md p;lia). change (4^2) with 16 in L1. change (4^3) with 64 in L2.
 fold XX in L1,L2.
 pose proof (LpN_lin (p-1)) as D1.
 assert (Ep:Z.of_nat p=2*Z.of_nat (PK ka)+2) by (unfold p;lia).
 assert (B1:Z.of_N (bneedG p)=8*Z.of_N (LpN (p-1))+2-3*Z.of_nat p).
 { unfold bneedG. rewrite C,LpF_eq. lia. }
 assert (B2:Z.of_N (lin3v07_zero.bnE p)=8*Z.of_N (LpN p)+2-3*Z.of_nat p).
 { unfold lin3v07_zero.bnE. pose proof (frz_room0 p) as F. rewrite <-fzcl_eq,C in F.
   rewrite LpN_eq. lia. }
 assert (P1:(1<=p)%nat) by (unfold p;lia).
 pose proof (LpN_lin p) as D2.
 split;[apply N.leb_le;rewrite C,LpF_eq;lia|].
 split;[lia|]. split.
 { rewrite B1. replace (8*Z.of_N (LpN (p-1))+2-3*Z.of_nat p) with ((2*Z.of_N (LpN (p-1))-1-6*z)*4) by lia.
   apply Z.mod_mul. lia. }
 split;[lia|].
 rewrite B2. replace (8*Z.of_N (LpN p)+2-3*Z.of_nat p) with ((2*Z.of_N (LpN p)-1-6*z)*4) by lia.
 apply Z.mod_mul. lia.
Qed.
End lin3v08_word.

Module lin3w58_marg.
Import List Arith Lia NArith ZArith Individual62 ES_v3 lin3e105_skel lin3e714_reserve lin3e714_train lin3e111_marg lin3e123_tg lin3e107_skel
 lin3f10_guard lin3f14_frozen lin3e82_word lin3e111_conv Bool lin3b1_jump lin3k_phi lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell
 lin3v04_frozen lin3w58_tight lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX lin3e131_foldw.frz1F BQ p4 vmk vtrain vend Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow
 N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc
 lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn
 lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt
 lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span
 lin3e584_row.profile.
Lemma vfrzN_mg Hd q Iv p g m : 2 <= q -> Mg (KE, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z ->
  nchk p g = true -> Nat.odd (bres Iv) = true ->
  exists s', vfrzN (KE, Hd, q, Iv) p g = Some s' /\ (Mg s' (2 * m - Z.of_N (6 * LpN p) - 40) /\ 2 * zl s' = 4 * zl (KE, Hd, q, Iv))%Z.
Proof.
Local Transparent BQ.
intros Hq HM Hm Hh HB HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  pose proof (bres_lt Iv) as BL. unfold vfrzN. cbv zeta. unfold lval. rewrite HB, HL. cbn [andb].
  assert (B13 : bres Iv = 1 \/ bres Iv = 3) by (destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate HL; lia). clear HL.
  generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; destruct B13 as [B13|B13]; rewrite B13; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; destruct B13 as [B13|B13]; rewrite B13; fin_mg2.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma vfrzN_sk Hd q Iv p g s' : 1 <= q -> vfrzN (KE, Hd, q, Iv) p g = Some s' -> hok Hd = true ->
  fits s' (KE, flipH (length Hd), (if Nat.eqb (length Hd) 1 then S q else q), 0).
Proof.
  intros Hq HV HH. unfold vfrzN in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM. destruct (p4_m4 q Hq) as [e4 Ee].
  destruct (nchk p g && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO].
  pose proof (bres_lt Iv) as BL.
  assert (B13 : bres Iv = 1 \/ bres Iv = 3) by (destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate CO; (clear - BL;lia)). clear CO.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH]; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [lia|]);
    clear - LM Ee B13; unfold bres in *; rewrite Ee; generalize dependent (LpN p); intros; lia.
Qed.
Local Opaque BQ.
Lemma refrozen_k r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 nchk p g=true -> margin r X KE h q 1 s ->
 exists a,vfrzN s p g=Some a /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B1:bres I=1) by (unfold bokP in R;lia).
 destruct (vfrzN_mg Hd q I p g m ltac:(lia) M B L G ltac:(rewrite B1;reflexivity)) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. split;[exact E|]. split.
 - pose proof (vfrzN_sk Hd q I p g a ltac:(lia) E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma tight_res p g1 : tightB p g1 = true -> rN (tightX p g1) = 1 /\ rN (tightR p g1) = 0.
Proof.
  intro H. destruct (tightB_ok p g1 H) as (Hp & (_ & _ & B3) & _). destruct (tightY_eq p g1 H) as (PY & _).
  destruct (Lp_mod4 (p + 1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p + 1)) as E1.
  assert (B4 : (tightE p g1 mod 4 = 3)%N).
  { apply N2Nat.inj. rewrite N2Nat.inj_mod. exact B3. }
  unfold rN, tightX, tightR. generalize dependent (tightE p g1). intros e. intros.
  pose proof (N.div_mod e 4 ltac:(lia)) as D. rewrite B4 in D. set (d := (e / 4)%N) in *. clearbody d.
  split; [replace (3 * e + 20)%N with (1 + (3 * d + 7) * 4)%N by lia; rewrite N.Div0.mod_add; reflexivity|].
  assert (EQ : exists k, (6 * LpN (p + 1) - 8 * LpN (p - 2) - 2 * e - 20 = k * 4)%N).
  { exists (6 * N.of_nat a - 2 * LpN (p - 2) - 2 * d - 5)%N. lia. }
  destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Theorem tight_word r P p h q c s g1 g2 : let q2 := if Nat.eqb h 1 then S (S (S q)) else S (S q) in
 rOK r -> 128<=P -> p+1<=P -> 66<=q -> q+2*p+6<=limit P -> tightB p g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ (q+2)<=Z.of_N (6*LpN (p-2)))%Z ->
 (BQ (q2+(p-2))<=Z.of_N (tightR p g1))%Z ->
 (BQ (q2+(p-2)+2+(p+1))<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 (BQ q<=Z.of_N (6*LpN (p-1)))%Z ->
 c=0 \/ c=2 \/ c=4 -> margin r (p4 P) K1 h q c s ->
 exists a,vtight s p g1 g2=Some a /\ margin r (p4 P) KV (flipH h) (q2+2*p+4) (rN (g2-bnE (p+1))) a.
Proof.
 intros q2 R0 L J Q U CB CG Rm RR Gp Rw Cc H.
 pose proof (big_price _ L) as X.
 destruct (tightB_ok p g1 CB) as (Hp & (_ & HE & _) & _). destruct (tight_res p g1 CB) as (RX & RY).
 assert (Q2:S (S q)<=q2<=S (S (S q))) by (unfold q2;destruct (Nat.eqb h 1);lia).
 assert (SZ:(16*p4 (p-1)<=p4 P /\ Z.of_N (6*LpN (p-1))+40<=32*p4 P /\ Z.of_N (6*LpN (p-2))+40<=32*p4 P /\
   Z.of_N (tightX p g1)<=64*p4 P /\ Z.of_N (tightR p g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E1:(p4 (p+1)=16*p4 (p-1))%Z) by (replace (p+1) with (S (S (p-1))) by lia;rewrite !p4S';lia).
   assert (E2:(p4 (p-1)=3*Z.of_nat (Lp (p-2))+1)%Z) by (replace (p-1) with (S (p-2)) by lia;apply lin3e136_gap.p4_Lp).
   assert (L1:Lp (p-1)=4*Lp (p-2)+1) by (replace (p-1) with (S (p-2)) by lia;reflexivity).
   assert (L3:Lp (p+1)=64*Lp (p-2)+21) by (replace (p+1) with (S (S (S (p-2)))) by lia;cbn [Lp];lia).
   pose proof (LpN_eq (p-2)). pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)).
   unfold tightX,tightR. (clear - E1 E2 H0 H1 H2 HE Hp L1 L3 M X; lia). }
 destruct SZ as (_ & S1 & S2 & S3 & S4).
 assert (WK:exists a,vwakeT s p=Some a /\ margin r (p4 P) KE h (S q) 1 a).
 { destruct (bounds_r r (p4 P) K1 h q c s R0 X ltac:(lia) H) as (m & M & B & D).
   destruct H as (F & _). destruct s as [[[j Hd] v] I].
   pose proof F as (-> & Len & -> & R).
   assert (BL:bres I<4) by (unfold bres;lia).
   assert (B02:Nat.even (bres I)=true).
   { unfold bokP in R. destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;(first [clear - BL Cc Hp R; lia | clear - Cc Hp R; lia | clear - BL; lia | lia]). }
   destruct (frz2F_mg Hd q I (p-1) m ltac:(lia) M B Rw) as (a & E & H & T).
   assert (HH:hok Hd=true).
   { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
     cbn [hok]. apply Nat.leb_le. lia. }
   exists a. unfold vwakeT. rewrite B02. split;[exact E|]. split.
   - pose proof (frz2F_sk _ _ _ _ _ E HH) as Fi. rewrite Len in Fi. exact Fi.
   - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc. }
 destruct WK as (a & Ea & Ha).
 assert (G1:(mkGc KE 1 (S q)<=Z.of_N (tightX p g1))%Z) by exact (N2Z.is_nonneg _).
 destruct (marker_r r (p4 P) KE h (S q) 1 a (tightX p g1) R0 X ltac:(lia) ltac:(discriminate) Ha G1 S3) as (b & Eb & Hb).
 rewrite RX in Hb.
 assert (NC:nchk (p-2) (tightY p g1)=true).
 { unfold nchk. apply andb_true_iff. split;[apply Nat.leb_le;lia|apply N.leb_le;unfold tightY;lia]. }
 destruct (refrozen_k r _ h (S (S q)) (p-2) b (tightY p g1) R0 X ltac:(lia)
   ltac:(replace (S (S q)) with (q+2) by lia;exact Rm) S2 NC Hb) as (e & Ee & He).
 fold q2 in He.
 destruct (units_from r P (flipH h) q2 0 e (p-2) R0 L ltac:(clear - Hp J;lia) ltac:(clear - Hp Q Q2 q2;lia) ltac:(clear - Hp Q2 U q2;lia) ltac:(left;reflexivity) He) as (d & Ed & Hd).
 destruct (end_false r _ (flipH h) (q2+(p-2)) d (tightR p g1) R0 X ltac:(lia) ltac:(split;[exact RR|exact S4]) Hd) as (u & Eu & Hu).
 rewrite RY in Hu.
 destruct (units_k r P (flipH h) (q2+(p-2)+2) u (p+1) R0 L ltac:(clear - Hp J;lia) ltac:(clear - Hp Q Q2 q2;lia) ltac:(clear - Hp Q2 U q2;lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (flipH h) (q2+(p-2)+2+(p+1)) v (g2-bnE (p+1))%N R0 X ltac:(lia) Gp Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vtight. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea,Eb,Ee,Ed,Eu,Ev. exact Et.
 - replace (q2+2*p+4) with (q2+(p-2)+2+(p+1)+3) by lia. exact Ht.
Qed.
End lin3w58_marg.

Module lin3w59_word.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3m2_ahalf lin3e712_rest lin3e137_cnt lin3e223_token lin3e223_cycle lin3e368_origin lin3e92_inv
 lin3e35_kap lin3e700_space lin3e91_chain lin3e787_stop lin3e705_end lin3e707_train lin3e714_reserve lin3e707_token lin3e223_place lin3e20_zone
 lin3i03_meter lin3i39_walk lin3e51_wakef lin3e93_sweep lin3e705_gate lin3e222_pair.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition shortCollide ka (rest G0:nat) : Prop :=
 let Y:=p4 (upperP ka) in
 forall qe c s0, (c=0 \/ c=4) -> 66<=qe -> qe+4*PK ka+16<=lin3e707_train.ceiling ka ->
  margin 9 Y K1 0 qe c s0 ->
  exists ob len e, StepM s0 ob len e /\
   margin 9 Y KV 1 (qe+4*PK ka+10) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) e /\
   forall X, ob X=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 X.
Definition restOf n q : nat :=
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 Z.to_nat (Z.of_nat (produced ka j d)-4-
   lin3e775_walk.shortCost (PK ka) (PK ka) (lin3e775_seed.lowStart (PK ka) (remT ka (j+6) (2+S (S d)))))%Z.
Definition collideAt n q : Prop :=
 forall G0, lin3f15_child.rearPrice (level n) G0 ->
  rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK (level n)+3))=3 -> shortCollide (level n) (restOf n q) G0.
Theorem switch_pass_word n q rear src :
 let m:=S n in let k:=level n in let h:=tailPairs q in let u:=turnsLeft m h in let d:=3+2*(q+2) in
 Nat.even m=false -> leftCount m=2 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) d MergeFour -> 4<=u -> Nat.even u=false ->
 collideAt n q -> lin3w59_tail.switchSiteX n q rear src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (margin 9 (p4 (upperP k)) KV 1 (lin3e456_mar.sweep_size m+5*PK k+16+u*(PK k+3)+d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k h u d Ev Two Room Room2 Test U4 Ue Coll Site.
 unfold lin3w59_tail.switchSiteX in Site. cbv zeta in Site.
 destruct Site as (g & s & mm & Rt & Pay & G4 & GU & S4 & Sc0 & R0 & R3 & Gt & CD & RP & RN & HR & At).
 fold k d in Pay,G4,GU,S4,Sc0,R0,R3,Gt,CD,RP,RN,HR,At.
 set (G0:=cycleRear k (firstIndex false (18+4*q)) d (lowerGap k (firstIndex false (18+4*q)) d (bigToken s mm))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Yp:(0<p4 (upperP k))%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;(first [clear - k; lia | clear; lia | lia])).
 assert (Cap:(Z.of_N g<=64*p4 (upperP k))%Z) by (clear - G4 GU Yp k; lia).
 destruct (lin3w59_pinchs.met_switch_pinch n q (Fb1R m) g Rt src Ev Two Room Room2 Test U4 Pay Cap At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold m k h u in Sz,Qc,Cf,Cc,En1.
 rewrite Ue in En1. cbn [negb] in En1.
 assert (Rg:rN g=0).
 { unfold rN. assert (E0:(g mod 4=0)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. exact G4. }
   rewrite E0. reflexivity. }
 rewrite Rg in Cc. change (4+0 mod 2) with 4 in Cc.
 assert (Ec:c=0 \/ c=4) by lia.
 pose proof (Coll G0 RP RN) as SC.
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP k)) KV 1 (qe+4*PK k+10) 3 e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) true qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den Rt 0inf=ob (den O 0inf)).
 { intros s0 Me. change (S m+2) with k in Me. unfold entryR in Me.
   assert (Q66:66<=qe).
   { pose proof (lin3e707_token.large_scale k ltac:(unfold k,level;(clear; lia))) as LS.
     assert (Mu:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;(clear - U4 u; lia)).
     rewrite Sz. unfold PK in *. (clear - LS Mu k m u; lia). }
   destruct (SC qe c s0 Ec Q66 Qc Me) as (ob & len & e & Stp & Mf & Ob).
   exists ob,len,e. split;[exact Stp|]. split;[fold k in Mf;rewrite RN in Mf;exact Mf|].
   rewrite HR,Ob. unfold restOf. fold k d. reflexivity. }
 destruct (met_step _ m _ Qe _ (den O) mid St En1) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|].
 unfold Qe in Md.
 replace (lin3e456_mar.sweep_size m+5*PK k+16+u*(PK k+3)+d) with (qe+4*PK k+10)
   by (rewrite Sz;unfold tailWait,d;(clear - k m u; lia)).
 exact Md.
Qed.
End lin3w59_word.

Module lin3w58_rest.
Import lin3b1_jump lin3e19_can lin3e774_residue lin3e775_seed lin3e772_index lin3e775_bill lin3e775_walk lin3e17_law lin3e83_law lin3e35_kap
 lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv
 lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR lin3e570_row.rowIn.
Lemma shortE_val n T : lin3e38_sz.RegSz n -> 15*lin3e775_walk.shortE n n T=256*(scale n*scale n)-480*(scale n*T)-76.
Proof.
 intro HR. unfold lin3e775_walk.shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (lin3e38_sz.L_A n HR) as EL.
 fold (scale n) in EL.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold lin3e774_residue.scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 fold (scale (S n)) in EcK. rewrite E3,lin3e774_residue.scaleS in EcK.
 assert (N1:(1<=n)%nat) by (pose proof (proj1 HR);lia).
 assert (E2:16*scale (n+n-2)=scale n*scale n).
 { replace (n+n-2)%nat with ((n-1)+(n-1))%nat by (clear - N1;lia). rewrite lin3e774_residue.scale_add.
   replace n with (S (n-1)) at 3 4 by lia. rewrite lin3e774_residue.scaleS. ring. }
 rewrite (lin3e774_residue.scaleS n).
 revert EcK EL E2. generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (scale n). clear.
 intros c L s2 X EcK EL E2.
 replace (X*(T+4*X+6*L-6)) with (X*T+4*(X*X)+2*(X*(3*L))-6*X) by ring. rewrite EL.
 replace (X*(4*X-1)) with (4*(X*X)-X) by ring. set (XX:=X*X) in *. set (XT:=X*T) in *. clearbody XX XT.
 change (Z.of_nat 0) with 0. lia.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP.
Lemma gap_sharp ka : (3<=ka)%nat ->
 let A:=4^Z.of_nat (PK ka) in let P:=Z.of_nat (PK ka) in
 4096*(A*A)<=15*(OGK ka-4-KKv ka-UKKv ka)<=4096*(A*A)+20000*(P*A).
Proof.
 intros K. cbv zeta.
 assert (R:RegA (PK ka)) by exact (regA_PL ka 0 K).
 pose proof (proj1 R) as U.
 pose proof (og_digit _ R (scale_four ka K)) as D.
 rewrite <-(OGf_eq _ R) in *.
 rewrite (UoP_K ka K),(KdP_K ka K),(KR_R _ U) in *. unfold OGf,PEf,KRf,Cwf,cKf,Lz in *.
 pose proof (L_A _ U) as L. pose proof (A_big _ U) as B.
 assert (P1:(5<=PK ka)%nat) by (pose proof (proj1 (large_scale ka K));unfold PK;lia).
 pose proof (p4_lin (PK ka) P1) as Lin.
 assert (E1:4*4^Z.of_nat (2*S (PK ka)-3)=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)).
 { rewrite <-Z.pow_add_r by lia. change 4 with (4^1) at 1.
   rewrite <-Z.pow_add_r by (clear - B P1;lia). f_equal. lia. }
 assert (E2:16^Z.of_nat (S (PK ka))=16*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { change 16 with (4^2) at 1. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - P1;lia).
   change 16 with (4^2). rewrite <-Z.pow_add_r by (clear - B P1;lia). f_equal. clear;lia. }
 assert (E3:4^Z.of_nat (S (PK ka))=4*4^Z.of_nat (PK ka)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3 in *.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by lia.
 set (Q:=4^Z.of_nat (2*S (PK ka)-3)) in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 set (L0:=Z.of_N (lin3b1_jump.LpN (PK ka))) in *.
 assert (P0:5<=P) by (unfold P;lia).
 clearbody Q A P L0. clear R U P1.
 match type of D with (?e mod 4=2)=>set (ee:=e) in * end.
 clear D. unfold ee. clear ee.
 assert (PA:0<=P*A) by (clear - B E1 E3 L Lin P0;nia).
 assert (PA5:5*A<=P*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (PA2:100*(P*A)<=A*A) by nia.
 assert (AB:1000000*A<=A*A) by (clear - B E1 E2 E3 L Lin P0;nia).
 assert (AL:A*L0*3=4*(A*A)-A) by nia.
 assert (X:A*(24*L0-9*P-4+(-12*L0-3*P-16))=12*(A*L0)-12*(P*A)-20*A) by ring.
 rewrite X.
 set (AA:=A*A) in *. set (PAv:=P*A) in *. set (AL0:=A*L0) in *.
 clearbody AA PAv AL0.
 pose proof (Z.div_mod (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Dv.
 pose proof (Z.mod_pos_bound (8*(16*AA)-30*(4*A)-8) 15 ltac:(lia)) as Mb.
 set (c:=(8*(16*AA)-30*(4*A)-8)/15) in *.
 set (m:=(8*(16*AA)-30*(4*A)-8) mod 15) in *. clearbody c m.
 clear - AL B Dv E1 E3 L Lin Mb P0 PA5 X;lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP.
Lemma rem_price ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 let a:=2^pK ka in let Y:=Yq ka i j in
 0<=Y /\ 12*remT ka i j<=7680*(a*a*a*Y)+384*(a*a*Y).
Proof.
 intros K J E. destruct (lin3v04_band.deficit_Y ka i j K J E) as (z & Z0 & Zn & D & _). cbv zeta. rewrite Z0.
 split;[lia|]. unfold deficit in D. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as a0.
 pose proof (lin3e134_tok.u_le ka K) as U.
 set (a:=2^pK ka) in *. assert (T:0<=a*(5*z+2)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U0:0<=uK ka) by (unfold uK;lia). lia.
Qed.
(* The rest behind the short word for any band lo..hi inside 421200..463100; every fixed band below and in lin3xg0_rest, lin3xs8_grest, lin3xs8_sharp is an instance *)
Lemma num_core lo hi a b2 b3 b4 q1 q2 q3 u z D x y Y : 421200<=lo -> hi<=463100 ->
 1048576<=a -> 0<=u -> u<=a -> 0<=z -> 4*z<=Y -> Y<=a -> b3*1048576<=b4 -> b2*1048576<=b3 -> a*1048576<=b2 -> 0<=q1 -> 0<=q2 ->
 lo*b4<=2400000*q3 -> 2400000*q3<=hi*b4 -> 2400000*q2<=hi*b3 -> 2400000*q1<=hi*b2 ->
 3*D=7680*q3+384*q2-16*q1-96*a-256*u-4*z-60 ->
 0<=x -> 261376*(12*x)<=7680*q3+384*q2 -> 0<=y -> 1021*(12*y)<=7680*q3+384*q2 ->
 400*b4<=D /\ 2*(lo*b4)-b4<=1875*D /\ 1875*D<=2*(hi*b4)+b4 /\ 2000*x<=b4 /\ y<=16*b4.
Proof.
 intros Hl Hh Ha U0 U1 Z0 Zb Yb Q1 Q2 Q3 N1 N2 H1 H2 H3 H4 HD X0 X1 Y0 Y1.
 assert (B2:0<=b2) by (clear -Ha Q3;lia). assert (B3:0<=b3) by (clear -B2 Q2;lia). assert (B4:0<=b4) by (clear -B3 Q1;lia).
 assert (G2:hi*b2<=463100*b2) by (apply Z.mul_le_mono_nonneg_r;lia). assert (G3:hi*b3<=463100*b3) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (G4:hi*b4<=463100*b4) by (apply Z.mul_le_mono_nonneg_r;lia). assert (G5:421200*b4<=lo*b4) by (apply Z.mul_le_mono_nonneg_r;lia).
 generalize dependent (lo*b4). generalize dependent (hi*b4). generalize dependent (hi*b3). generalize dependent (hi*b2). clear Hl Hh. intros.
 repeat split;lia.
Qed.
Section Num.
Variables lo hi : Z.
Hypothesis L0 : 421200<=lo.
Hypothesis L2 : hi<=463100.
Variables a Y A P x y D c u z : Z.
Hypothesis Ha : 1048576<=a.
Hypothesis HA : A=16*(a*a*a*a).
Hypothesis HP : 0<=P /\ 1000000*P<=A.
Hypothesis HY : lo*a<=2400000*Y<=hi*a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z /\ Y=5*z+2.
Hypothesis HD : 3*D=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Hypothesis Hx : 0<=x /\ 261376*(12*x)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hy : 0<=y /\ 1021*(12*y)<=7680*(a*a*a*Y)+384*(a*a*Y).
Hypothesis Hc : 4096*(A*A)<=15*c<=4096*(A*A)+20000*(P*A).
Lemma num_D : 400*(a*a*a*a)<=D /\ 2*(lo*(a*a*a*a))-a*a*a*a<=1875*D /\ 1875*D<=2*(hi*(a*a*a*a))+a*a*a*a /\ 2000*x<=a*a*a*a /\ y<=A.
Proof.
 assert (P2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:0<=a*a*a) by (apply Z.mul_nonneg_nonneg;(clear - Ha P2;lia)).
 assert (Ub:hi*a<=463100*a) by (apply Z.mul_le_mono_nonneg_r;lia). assert (Lb:421200*a<=lo*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H1:a*a*a*(lo*a)<=a*a*a*(2400000*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*a*a*(2400000*Y)<=a*a*a*(hi*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:a*a*(2400000*Y)<=a*a*(hi*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:a*(2400000*Y)<=a*(hi*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H5:0<=a*a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H5':0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:a*a*a*1048576<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q2:a*a*1048576<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q3:a*1048576<=a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(lo*a)) with (lo*(a*a*a*a)) in H1 by ring. replace (a*a*a*(2400000*Y)) with (2400000*(a*a*a*Y)) in H1,H2 by ring.
 replace (a*a*a*(hi*a)) with (hi*(a*a*a*a)) in H2 by ring. replace (a*a*(2400000*Y)) with (2400000*(a*a*Y)) in H3 by ring.
 replace (a*a*(hi*a)) with (hi*(a*a*a)) in H3 by ring. replace (a*(2400000*Y)) with (2400000*(a*Y)) in H4 by ring.
 replace (a*(hi*a)) with (hi*(a*a)) in H4 by ring.
 destruct Hx as (X0 & X1). destruct Hy as (Y0 & Y1). destruct Hu as (U0 & U1). destruct Hz as (Z0 & Z1).
 assert (Yb:Y<=a) by lia. assert (YY:0<=Y) by lia. assert (Zb:4*z<=Y) by lia. rewrite HA.
 clear HA Hc HP HY Hx Hy Hu Hz Z1.
 exact (num_core lo hi a (a*a) (a*a*a) (a*a*a*a) (a*Y) (a*a*Y) (a*a*a*Y) u z D x y Y L0 L2 Ha U0 U1 Z0 Zb Yb Q1 Q2 Q3 H5' H5 H1 H2 H3 H4 HD X0 X1 Y0 Y1).
Qed.
Lemma num_rest : let sE:=256*(A*A)-480*(A*(24*A-D))-76 in
 forall R,15*R=15*(128*(A*x)+x+4*y+c-4)-(sE+90*P+180) -> 0<=R /\ (1920000-4*hi-4)*(A*A)<=1875*R<=(1920000-4*lo+16)*(A*A).
Proof.
 intros sE R E. destruct num_D as (_ & D1 & D2 & X1 & Y1). unfold sE in E.
 assert (A0:1048576<=A).
 { assert (P3:1<=a*a*a) by (apply Z.lt_pred_le;apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia).
   assert (G:1*a<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). clear -HA G Ha. lia. }
 assert (B1:2*(lo*A)-A<=30000*D) by (rewrite HA;replace (lo*(16*(a*a*a*a))) with (16*(lo*(a*a*a*a))) by ring;clear -D1;lia).
 assert (B2:30000*D<=2*(hi*A)+A) by (rewrite HA;replace (hi*(16*(a*a*a*a))) with (16*(hi*(a*a*a*a))) by ring;clear -D2;lia).
 assert (B3:32000*x<=A) by (clear -HA X1;lia).
 destruct Hx as (X0 & _). destruct Hy as (Y0 & _). destruct HP as (P0 & P1). destruct Hc as (C1 & C2). clear D1 D2 X1 HA HD Hx Hy Hz HY Hu HP Hc.
 assert (M1:A*(2*(lo*A)-A)<=A*(30000*D)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:A*(30000*D)<=A*(2*(hi*A)+A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M3:A*(32000*x)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M4:A*(1000000*P)<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M5:A*1048576<=A*A) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M6:0<=A*x) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M7:0<=P*A) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M8:hi*(A*A)<=463100*(A*A)) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (A*(2*(lo*A)-A)) with (2*(lo*(A*A))-A*A) in M1 by ring. replace (A*(30000*D)) with (30000*(A*D)) in M1,M2 by ring.
 replace (A*(2*(hi*A)+A)) with (2*(hi*(A*A))+A*A) in M2 by ring.
 replace (A*(32000*x)) with (32000*(A*x)) in M3 by ring. replace (A*(1000000*P)) with (1000000*(P*A)) in M4 by ring.
 replace (A*(24*A-D)) with (24*(A*A)-A*D) in E by ring.
 replace ((1920000-4*hi-4)*(A*A)) with (1920000*(A*A)-4*(hi*(A*A))-4*(A*A)) by ring. replace ((1920000-4*lo+16)*(A*A)) with (1920000*(A*A)-4*(lo*(A*A))+16*(A*A)) by ring.
 generalize dependent (lo*(A*A)). generalize dependent (hi*(A*A)). generalize dependent (A*A). generalize dependent (A*D). generalize dependent (A*x). generalize dependent (P*A). clear -A0 P0 P1 X0 Y0 Y1 B3. intros. repeat split; lia.
Qed.
End Num.
Lemma band_multiplier lo hi k q : 421200<=lo -> hi<=463100 -> lo*2^pK k<=2400000*(1021*256*1021*lin3e699_pin.measured k q)<=hi*2^pK k -> lin3e699_pin.fourthBand k q.
Proof.
 intros A B H. unfold lin3e699_pin.fourthBand. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (2^pK k) ltac:(lia) A). pose proof (Z.mul_le_mono_nonneg_r _ _ (2^pK k) ltac:(lia) B). lia.
Qed.
Theorem band_rest n q lo hi : 421200<=lo -> hi<=463100 -> (6<=lin3e221_loop.level n)%nat -> lo*2^pK (lin3e221_loop.level n)<=2400000*(1021*256*1021*lin3e699_pin.measured (lin3e221_loop.level n) q)<=hi*2^pK (lin3e221_loop.level n) ->
 let P:=PK (lin3e221_loop.level n) in let g:=lin3w59_word.restOf n q in
 (g mod 4=3)%nat /\ (1920000-4*hi-4)*p4 (2*P)<=1875*Z.of_nat g<=(1920000-4*lo+16)*p4 (2*P).
Proof.
 intros L0 L2 K7 H. set (k:=lin3e221_loop.level n) in *. cbv zeta. assert (K:(3<=k)%nat) by lia.
 pose proof (band_multiplier lo hi _ _ L0 L2 H) as FB.
 pose proof (lin3e699_pin.fourth_break k q K7 FB) as (_ & M2 & E4 & E6 & _).
 pose proof (lin3e699_pin.fourth_date k q K7 FB) as LT.
 pose proof (proj1 (lin3e699_bound.turn_spec k K7)) as TS. pose proof (lin3e699_space.mature_room k K7) as MR.
 set (i:=(20+8*(q+2))%nat) in *. set (t:=(3+2*(q+2))%nat) in *.
 assert (LE:lin3e224_class.largeExp k i t) by (apply lin3e525_relay.current_range;lia).
 destruct (lin3e308_factor.four_amounts k i t K LE) as (A2 & A4 & A6 & _).
 assert (U:amount k i t=lin3e699_pin.measured k q) by apply lin3e699_guard.meter_formula. rewrite U in A2,A4,A6.
 assert (Er:lin3w59_word.restOf n q=Z.to_nat (Z.of_nat (produced k i t)-4-
   lin3e775_walk.shortCost (PK k) (PK k) (lin3e775_seed.lowStart (PK k) (remT k (i+6) (2+S (S t)))))).
 { unfold lin3w59_word.restOf. cbv zeta. fold k t. replace (lin3e368_origin.firstIndex false (18+4*q))%nat with i; [reflexivity|].
   unfold i,lin3e368_origin.firstIndex. unfold lin3e368_origin.origin. lia. }
 pose proof (lin3w59_price.produced_res k i t K M2 E4) as PR.
 destruct M2 as ((V & C) & Vh & _). destruct E4 as (V4 & D4). destruct E6 as (V6 & D6).
 pose proof (computed_gap k i t K (conj V C) (conj V4 D4)) as W. unfold cycleGap in W.
 change (valOK k (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X6:expOK (i+6) (2+S (S t))) by (unfold expOK,valOK in *;lia).
 destruct (remT_range k K (i+2) (S (2+t)) ltac:(lia) X2 C) as (R2 & _).
 destruct (remT_range k K (i+4) (S (2+t)) ltac:(lia) X4 D4) as (R4 & _).
 destruct (rem_price k (i+2) (S (2+t)) K ltac:(lia) X2) as (Y2 & Q2).
 destruct (rem_price k (i+4) (S (2+t)) K ltac:(lia) X4) as (Y4 & Q4).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) K ltac:(lia) X6) as (z & Z0 & Zn & DE & EA). cbv zeta in DE,Q2,Q4.
 rewrite <-Z0 in DE.
 change (Yq k (i+2) (S (2+t))) with (amount k (i+2) (S t)) in *. change (Yq k (i+4) (S (2+t))) with (amount k (i+4) (S t)) in *.
 change (Yq k (i+6) (2+S (S t))) with (amount k (i+6) (S (S t))) in *.
 rewrite A2 in *. rewrite A4 in *. rewrite A6 in *.
 set (ms:=lin3e699_pin.measured k q) in *. set (Y:=1021*256*1021*ms) in *.
 pose proof (lin3e134_tok.u_le k K) as Uu. pose proof (lin3e134_tok.p_big k K) as Pb.
 assert (Ha:1048576<=2^pK k) by (change 1048576 with (2^20);apply Z.pow_le_mono_r;(clear - Pb k;lia)).
 set (a:=2^pK k) in *.
 assert (HR:lin3e38_sz.RegSz (PK k)) by exact (proj1 (regA_PL k 0 K)).
 assert (HC:lin3e39_sz.ChSz (PK k)) by exact (lin3e39_sz.chP k K).
 set (T:=lin3e775_seed.lowStart (PK k) (remT k (i+6) (2+S (S t)))) in *.
 pose proof (shortE_val (PK k) T HR) as SV.
 pose proof (lin3v08_short.short_cost_form (PK k) T HC) as SF.
 pose proof (gap_sharp k K) as GS. cbv zeta in GS.
 assert (ET:T=24*4^Z.of_nat (PK k)-deficit k (i+6) (2+S (S t))).
 { unfold T,lin3e775_seed.lowStart,lin3e772_index.chargeAt,lin3e774_residue.scale,deficit. lia. }
 unfold lin3e774_residue.scale in SV.
 set (x:=remT k (i+2) (S (2+t))) in *. set (y:=remT k (i+4) (S (2+t))) in *.
 set (c:=OGK k-4-KKv k-UKKv k) in *.
 replace ((AvK k+1)*x+OGK k-4-KKv k+4*y-UKKv k) with (128*(4^Z.of_nat (PK k)*x)+x+4*y+c) in W by (unfold c;ring).
 assert (E2p:p4 (2*PK k)=4^Z.of_nat (PK k)*4^Z.of_nat (PK k)).
 { rewrite p4_eq,<-Z.pow_add_r by (clear - k;lia). f_equal. clear - k;lia. }
 assert (Pl:1000000*Z.of_nat (PK k)<=4^Z.of_nat (PK k)).
 { pose proof (lin3e123_tg.pow4_grow (PK k) ltac:(unfold PK,pK in *;(clear - Ha L0 Pb a k;lia))) as Gw. rewrite p4_eq in Gw.
   assert (F:(Z.of_nat (PK k)+2)*1<=(Z.of_nat (PK k)+2)^4).
   { replace ((Z.of_nat (PK k)+2)^4) with ((Z.of_nat (PK k)+2)*((Z.of_nat (PK k)+2)*(Z.of_nat (PK k)+2)*(Z.of_nat (PK k)+2))) by ring.
     apply Z.mul_le_mono_nonneg_l;[(clear - k;lia)|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];(clear - k;lia). }
   change (2^43) with 8796093022208 in Gw. clear - EA Gw Ha PR Pb SF SV T a i k t;lia. }
 set (D:=deficit k (i+6) (2+S (S t))) in *.
 set (R:=Z.of_nat (produced k i t)-4-lin3e775_walk.shortCost (PK k) (PK k) T) in *.
 assert (HPl:0<=Z.of_nat (PK k) /\ 1000000*Z.of_nat (PK k)<=4^Z.of_nat (PK k)) by (split;[apply Nat2Z.is_nonneg|exact Pl]).
 assert (HX:0<=x /\ 261376*(12*x)<=7680*(a*a*a*Y)+384*(a*a*Y)).
 { split;[clear -R2;unfold RloN in R2;lia|].
   replace (a*a*a*Y) with (261376*(a*a*a*(1021*ms))) by (unfold Y;ring). replace (a*a*Y) with (261376*(a*a*(1021*ms))) by (unfold Y;ring).
   clear -Q2. revert Q2. generalize (a*a*a*(1021*ms)) (a*a*(1021*ms)). intros. lia. }
 assert (HYy:0<=y /\ 1021*(12*y)<=7680*(a*a*a*Y)+384*(a*a*Y)).
 { split;[clear -R4;unfold RloN in R4;lia|].
   replace (a*a*a*Y) with (1021*(a*a*a*(256*1021*ms))) by (unfold Y;ring). replace (a*a*Y) with (1021*(a*a*(256*1021*ms))) by (unfold Y;ring).
   clear -Q4. revert Q4. generalize (a*a*a*(256*1021*ms)) (a*a*(256*1021*ms)). intros. lia. }
 pose proof (num_rest lo hi L0 L2 a Y (4^Z.of_nat (PK k)) (Z.of_nat (PK k)) x y D c (uK k) z Ha EA HPl H Uu
   (conj Zn Z0) DE HX HYy GS) as NR.
 cbv zeta in NR. assert (ER:15*R=15*(128*(4^Z.of_nat (PK k)*x)+x+4*y+c-4)-(256*(4^Z.of_nat (PK k)*4^Z.of_nat (PK k))-480*(4^Z.of_nat (PK k)*(24*4^Z.of_nat (PK k)-D))-76+90*Z.of_nat (PK k)+180)).
 { unfold R. rewrite SF,W. rewrite <-ET. clear -SV. revert SV.
   generalize (lin3e775_walk.shortE (PK k) (PK k) T). generalize (4^Z.of_nat (PK k)*T). generalize (4^Z.of_nat (PK k)*x).
   generalize (4^Z.of_nat (PK k)*4^Z.of_nat (PK k)). generalize (Z.of_nat (PK k)). clear. intros. lia. }
 specialize (NR R ER). clear ER. destruct NR as (Rn & NR).
 rewrite <-E2p in NR.
 rewrite Er. rewrite Z2Nat.id by exact Rn. split;[|exact NR].
 assert (Tn:T<0).
 { destruct (num_D lo hi L0 L2 a Y (4^Z.of_nat (PK k)) x y D (uK k) z Ha EA H Uu (conj Zn Z0) DE HX HYy) as (D1 & _).
   rewrite ET,EA. assert (F4:0<a*a*a*a) by (clear -Ha;repeat apply Z.mul_pos_pos;lia). clear -D1 F4. lia. }
 destruct (lin3v08_short.short_even_pos (PK k) T HR Tn) as (_ & S4).
 pose proof (lin3f14_gap.scale_four k K) as P4.
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by exact Rn. unfold R. rewrite SF.
 clear -PR S4 P4. pose proof (Nat.div_mod_eq (PK k) 4) as DP. rewrite P4 in DP.
 set (e:=lin3e775_walk.shortE (PK k) (PK k) T) in *. set (w:=Z.of_nat (produced k i t)) in *. clearbody e w. change (Z.of_nat 4) with 4. change (Z.of_nat 3) with 3.
 lia.
Qed.

Definition tightFour k q := let x:=1021*256*1021*lin3e699_pin.measured k q in 4614*2^pK k<=24000*x /\ 24000*x<=4631*2^pK k.
Lemma tight_multiplier k q : tightFour k q -> lin3e699_pin.fourthBand k q.
Proof. unfold tightFour,lin3e699_pin.fourthBand. cbv zeta. pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. Qed.
Lemma tight_date k q : (6<=k)%nat -> tightFour k q -> lin3e699_guard.lastTurn k=q.
Proof. intros K H. exact (lin3e699_pin.fourth_date k q K (tight_multiplier _ _ H)). Qed.
Lemma tight_stop k q : tightFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intro H. pose proof (tight_multiplier _ _ H) as [A B]. cbv zeta in A,B. unfold lin3e787_stop.chooseStop. cbv zeta.
 assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Theorem rest_at n q : (6<=lin3e221_loop.level n)%nat -> tightFour (lin3e221_loop.level n) q ->
 let P:=PK (lin3e221_loop.level n) in let g:=lin3w59_word.restOf n q in
 (g mod 4=3)%nat /\ 36*p4 (2*P)+20*Z.of_nat P<=Z.of_nat g<=40*p4 (2*P)-20*Z.of_nat P.
Proof. intros K H. destruct (band_rest n q 461400 463100 ltac:(lia) ltac:(lia) K ltac:(unfold tightFour in H;cbv zeta in H;lia)) as (M & B). split;[exact M|]. cbv zeta.
 set (P:=PK (lin3e221_loop.level n)) in *. pose proof (proj1 (lin3e707_token.large_scale (lin3e221_loop.level n) ltac:(lia))) as Big.
 pose proof (lin3e123_tg.pow4_grow (2*P) ltac:(unfold P,PK;lia)) as G.
 pose proof (Z.pow_le_mono_r (Z.of_nat (2*P)+2) 1 4 ltac:(lia) ltac:(lia)) as G1. rewrite Z.pow_1_r in G1. lia.
Qed.
Theorem tight_at n q : (6<=lin3e221_loop.level n)%nat -> tightFour (lin3e221_loop.level n) q ->
 lin3w58_tight.tightB (2*PK (lin3e221_loop.level n)+2) (N.of_nat (lin3w59_word.restOf n q))=true.
Proof.
 intros K H. destruct (rest_at n q K H) as (M & B).
 pose proof (proj1 (lin3e707_token.large_scale (lin3e221_loop.level n) ltac:(lia))) as Big.
 apply lin3w58_band.tight_of_rest;[unfold PK;lia|exact M|right;exact B].
Qed.
End lin3w58_rest.

Module lin3w59_bridge.
Import lin3e221_loop lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train lin3e216_room
 lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Lemma bnE_bneed p g : lin3e51_wakef.bchk p g=true -> lin3v07_zero.bnE p=lin3e51_wakef.bneed p.
Proof.
 intro B. unfold lin3e51_wakef.bchk in B. apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ F].
 apply Nat.eqb_eq in F. rewrite lin3e51_wakef.fzcl_eq in F.
 pose proof (lin3e98_frz0.frz_room0 p) as R.
 unfold lin3v07_zero.bnE,lin3e51_wakef.bneed. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Theorem collide_from_tight ka rest G0 :
 3<=ka -> lin3w58_tight.tightB (2*PK ka+2) (N.of_nat rest)=true -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros K TB (Bc & Wlo & Whi) qe c s0 Ec Q66 Qc M.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 set (p:=2*PK ka+2) in *. set (P:=upperP ka) in *.
 set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia).
 rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (SC:forall x,x<=lin3e707_train.ceiling ka -> (BQ x<=p4 (P0K ka))%Z).
 { intros x Hx. apply lin3e707_cost.small_cost;[lia|rewrite Ce;exact Hx]. }
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;unfold P in *;lia).
 assert (L6:forall y,P0K ka<=y -> (p4 (P0K ka)<=Z.of_N (6*LpN y))%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy). lia. }
 destruct (lin3w58_tight.tightB_ok p g1 TB) as (Hp & (Ba & Bb & Bm) & _).
 destruct (lin3w58_tight.tightY_eq p g1 TB) as (TY & _).
 assert (ER:(Z.of_N (lin3w58_tight.tightR p g1)=
   Z.of_N (6*LpN (p+1))-Z.of_N (8*LpN (p-2))-2*Z.of_N (lin3w58_tight.tightE p g1)-20)%Z).
 { unfold lin3w58_tight.tightR. clear - B1 Ba Big C1 Ep Hp P PKe TY Wlo g1 g2 p;lia. }
 assert (E6:(2*Z.of_N (lin3w58_tight.tightE p g1)<=12*Z.of_N (LpN (p-2)))%Z).
 { rewrite LpN_eq. destruct Bb as [Bb|(_ & Bb)];(clear - B1 Ba Bb Big C1 Ep Hp P PKe Wlo g1 g2 p;lia). }
 assert (L64:(Z.of_N (LpN (p+1))=64*Z.of_N (LpN (p-2))+21)%Z).
 { pose proof (lin3e17_law.LpN_Z (p+1)) as A1. pose proof (lin3e17_law.LpN_Z (p-2)) as A2.
   replace (Z.of_nat (S (p+1))) with (Z.of_nat (S (p-2))+3)%Z in A1 by lia.
   rewrite Z.pow_add_r in A1 by (clear - Big Ep Hp PKe p;lia). change (4^3)%Z with 64%Z in A1. clear - A1 A2 B1 Big C1 Ep Hp P PKe Wlo g2 p;lia. }
 pose proof (L6 (p-2) ltac:(unfold p;(clear - Big Hp PKe p;lia))) as L6a.
 assert (TR:(BQ (S (S qe)+(p-2))<=Z.of_N (lin3w58_tight.tightR p g1))%Z).
 { pose proof (SC (S (S qe)+(p-2)) ltac:(unfold p in *;lia)) as S1. rewrite ER. lia. }
 assert (EBz:Z.of_N (g2-lin3v07_zero.bnE (p+1))=Z.of_N (N.of_nat G0-lin3e51_wakef.bneed (p+1))) by (rewrite EB;reflexivity).
 pose proof (SC (S (S qe)+(p-2)+2+(p+1)) ltac:(unfold p in *;(clear - B1 C1 EB EBz Hp P Qc Wlo g2;lia))) as S2.
 pose proof (SC qe ltac:(clear - Big Hp PKe Qc p;lia)) as S3. pose proof (SC (qe+2) ltac:(clear - Big Hp PKe Qc p;lia)) as S4.
 pose proof (L6 (p-1) ltac:(unfold p;(clear - Big Hp PKe p;lia))) as L6b.
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. (clear - Ba Big Ce Cl E6 ER Hp L64 Q66 Qc TY g1; nia). }
 destruct (lin3w58_marg.tight_word 9 P p 0 qe c s0 g1 g2 ltac:(unfold rOK;(clear; lia)) ltac:(unfold P in *;(clear - Big Hp PKe UPe p; lia)) ltac:(unfold P,p in *;(clear - Big Hp PKe UPe; lia))
   Q66 Lim TB Hg2 ltac:((clear - Ba Big C1 E6 EB EBz Ep Hp L6a P PKe S4 Wlo g1 g2 p; lia)) TR ltac:(cbn [Nat.eqb];rewrite EBz;(clear - B1 C1 EB EBz Hp P S2 Whi Wlo g2 p; lia)) ltac:((clear - B1 C1 EB EBz Hp L6b P S3 Wlo g2 p; lia)) ltac:((clear - B1 C1 EB EBz Ec Hp P Wlo g2 p; lia)) M) as (a & V & Ma).
 cbn [Nat.eqb lin3e105_skel.flipH] in Ma.
 exists (lin3w58_tight.tightO p g1 g2),(lin3w58_tight.tightL p g1 g2),a.
 split;[exact (lin3w58_tight.tight_motion _ _ _ _ _ V)|]. split.
 - replace (qe+4*PK ka+10) with (S (S qe)+2*p+4) by (unfold p;lia).
   rewrite <-EB. exact Ma.
 - intro X. unfold lin3w58_tight.tightO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia.
   rewrite lin3e77_real.WOv_fzB by (unfold p;(clear - Big Hp PKe p;lia)). reflexivity.
Qed.
Theorem collide_at n q :
 lin3w58_tight.tightB (2*PK (level n)+2) (N.of_nat (lin3w59_word.restOf n q))=true -> lin3w59_word.collideAt n q.
Proof.
 intros TB G0 RP _. apply collide_from_tight;[unfold level;lia|exact TB|exact RP].
Qed.
End lin3w59_bridge.

Module lin3w59_read.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e787_visit lin3e223_place lin3e368_origin
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e705_gate lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition qeSw n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 lin3e456_mar.sweep_size m+5*PK k+15+turnsLeft m (lin3e705_gate.tailPairs q)*(PK k+3)+d.
Definition switchBand k q : Prop :=
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 (421*4^Z.of_nat (PK k)<15*lin3e701_range.deficit k (j+6) (2+S (S d))<=472*4^Z.of_nat (PK k))%Z.
Local Transparent upperP.
End lin3w59_read.

Module lin3xg0_room.
(* The short word collides as wanted when the rest behind it is 3 mod 4 and between 44 and 200 times 4^(2 PK) (collide_from_room). *)
Import lin3e221_loop lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train lin3e216_room
 lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem collide_from_room ka rest G0 :
 let XX:=(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z in
 3<=ka -> rest mod 4=3 -> (44*XX<=Z.of_nat rest<=200*XX)%Z -> lin3f15_child.rearPrice ka G0 ->
 lin3w59_word.shortCollide ka rest G0.
Proof.
 intros XX K M4 (R1 & R2) (Bc & Wlo & Whi) qe c s0 Ec Q66 Qc M.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (W1 & W2 & W3 & _). cbv zeta in W2. fold XX in W2.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear; lia). }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;(clear; lia)).
 assert (EX:XX=p4 (2*PK ka)) by (unfold XX;rewrite p4_eq,<-Z.pow_add_r by (clear;lia);f_equal;(clear;lia)).
 set (p:=2*PK ka+2) in *. set (P:=upperP ka) in *.
 set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Eg:Z.of_N g1=Z.of_nat rest) by (unfold g1;lia).
 assert (SC:forall x,x<=lin3e707_train.ceiling ka -> (BQ x<=p4 (P0K ka))%Z).
 { intros x Hx. apply lin3e707_cost.small_cost;[(clear - Big; lia)|rewrite Ce;exact Hx]. }
 assert (C0:(p4 (P0K ka)<=XX)%Z) by (rewrite EX;apply lin3e216_room.compare_p4;lia).
 assert (C1:(16*XX<=p4 P)%Z).
 { rewrite EX. replace (16*p4 (2*PK ka))%Z with (p4 (2*PK ka+2)) by (rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by (first [clear - Big PKe; lia | clear; lia | lia]);change (4^Z.of_nat 2)%Z with 16%Z;ring).
   apply lin3e216_room.compare_p4. unfold P in *. (clear - Big PKe UPe; lia). }
 assert (L6:forall y,P0K ka<=y -> (p4 (P0K ka)<=Z.of_N (6*LpN y))%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy). lia. }
 assert (U6:forall y,S y<=P -> (Z.of_N (6*LpN y)+40<=32*p4 P)%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq in Lz. pose proof (lin3e216_room.compare_p4 _ _ Hy).
   assert (40<=p4 P)%Z by (pose proof (lin3e216_room.compare_p4 3 P ltac:(unfold P in *;(clear - Big PKe UPe; lia))) as H4;rewrite (p4_eq 3) in H4;change (4^Z.of_nat 3)%Z with 64%Z in H4;(clear - H4 P; lia)). clear - B1 C0 C1 H Lz P XX;lia. }
 assert (Lim:qe+2*p+6<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. (clear - Big Ce Cl Q66 Qc; nia). }
 assert (Bn:(lin3e126_foldz.bneedG p<=g1)%N) by lia.
 assert (Bg:lin3e126_foldz.bchkG p g1=true).
 { unfold lin3e126_foldz.bchkG. rewrite W1. rewrite (proj2 (Nat.leb_le 3 p)) by (unfold p;(clear - Big PKe;lia)). rewrite (proj2 (N.leb_le _ _) Bn). reflexivity. }
 assert (Eb:Z.of_N (g1-lin3e126_foldz.bneedG p)=(Z.of_nat rest-Z.of_N (lin3e126_foldz.bneedG p))%Z) by (clear - B1 C0 C1 P R1 W2 Wlo XX g1 g2 p; lia).
 pose proof (SC qe ltac:(clear - Big PKe Qc;lia)) as S1. pose proof (SC (qe+p) ltac:(unfold p in *;(clear - Big PKe Qc; lia))) as S2.
 destruct (lin3v07_marg.short_word 9 P p 0 qe c s0 g1 ltac:(unfold rOK;(clear;lia)) ltac:(unfold P in *;(clear - Big PKe UPe;lia)) ltac:(unfold P,p in *;(clear - Big PKe UPe; lia)) Q66 ltac:(clear - Big Lim P PKe p;lia)
   ltac:(pose proof (L6 (p-1) ltac:(unfold p;(clear - Big PKe; lia)));(clear - B1 C0 C1 Eb H P R1 S1 W2 Wlo XX g1 g2 p;lia)) (U6 (p-1) ltac:(unfold P,p in *;(clear - Big PKe UPe; lia))) Bg ltac:(rewrite Eb;(clear - B1 C0 C1 Eb P R1 R2 S2 W2 Wlo XX g1 g2 p; lia)) ltac:(clear - Ec;lia) M) as (a & E1 & Ma).
 assert (Rs:lin3e105_skel.rN (g1-lin3e126_foldz.bneedG p)=3).
 { unfold lin3e105_skel.rN. assert (E0:((g1-lin3e126_foldz.bneedG p) mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod,Eb. change (Z.of_N 4) with 4%Z. change (Z.of_N 3) with 3%Z.
     rewrite Zminus_mod,W3. assert (M4z:(Z.of_nat rest mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,M4;reflexivity). rewrite M4z. reflexivity. }
   rewrite E0. reflexivity. }
 rewrite Rs in Ma.
 replace (2*PK ka+3) with (p+1) in * by (unfold p;lia).
 pose proof (SC (qe+p+2) ltac:(unfold p in *;(clear - Big PKe Qc;lia))) as S3. pose proof (SC (qe+p+2+(p+1)) ltac:(unfold p in *;(clear - Qc;lia))) as S4. pose proof (SC (qe+p+2+(p+1)+1) ltac:(unfold p in *;(clear - Qc;lia))) as S5.
 assert (C2:(p4 (P0K ka)<=p4 P)%Z) by (clear - B1 C0 C1 P Wlo XX g2 p;lia).
 pose proof (lin3v04_frozen.frozen_entry 9 P (PK ka) true (qe+p+2) 3 a g2) as Fe. cbv zeta in Fe. replace (2*PK ka+3) with (p+1) in Fe by (unfold p;(clear;lia)).
 destruct (Fe ltac:(unfold rOK;(clear;lia)) ltac:(unfold P in *;(clear - Big PKe UPe; lia)) ltac:(unfold P,p in *;(clear - Big PKe UPe; lia)) ltac:((clear - Big PKe Q66 p; lia)) ltac:(clear - Lim P p;lia)
   ltac:(pose proof (L6 (p+1) ltac:(unfold p;(clear - Big PKe; lia)));(clear - B1 C0 C1 Eb H P R1 S3 W2 Wlo XX g1 g2 p; lia)) (U6 (p+1) ltac:(unfold P,p in *;(clear - Big PKe UPe; lia))) Bc ltac:((clear - B1 C0 C1 P S4 Wlo XX g2 p; lia)) ltac:((clear - B1 C0 C1 P S5 Whi Wlo XX g2 p; lia)) (conj (or_introl eq_refl) Ma)) as (e & E2 & Me).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ (lin3v07_marg.short_motion _ _ _ _ E1) (lin3i03_meter.vitemVM_ok _ _ _ E2))|]. split.
 - replace (qe+4*PK ka+10) with (qe+p+2+(p+1)+3) by (unfold p;(clear;lia)). exact Me.
 - intro X. unfold lin3e222_pair.olderGap,g1. rewrite Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;(clear;lia)).
   rewrite lin3e77_real.WOv_fzB by (clear - p;lia). replace (p+1) with (S p) by (clear - p;lia). rewrite lin3e77_real.WOv_fzB by (unfold p;(clear - Big PKe; lia)).
   replace (S p) with (2*PK ka+3) by (unfold p;(clear;lia)). unfold g2.
   change (lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) (N.of_nat G0)) X) with (fzB (2*PK ka+3) ([S0]^^(N.to_nat (N.of_nat G0)) *> X)). rewrite Nat2N.id. reflexivity.
Qed.
End lin3xg0_room.

Module lin3xi3_marg.
(* the collision law with its margin: from KE (one head digit, residue 0) in front of fzB p 0^g1 fzB (p+1) 0^g2 to KV, one head digit, q + 2p + 7 pairs, the relative margin kept. *)
Import Individual62 lin3b1_jump lin3e82_word lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e111_marg lin3e111_conv
 lin3e123_tg lin3e714_reserve lin3e714_train lin3f10_guard lin3f14_frozen lin3k_phi lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc
 lin3w58_cell lin3w58_marg lin3e93_sweep lin3xi3_cell.
Local Open Scope nat_scope.
Local Opaque p4 BQ vmk vtrain vend.
Lemma low_mg hd q Iv p X0 m :
 2<=q -> Mg (KE,[hd],q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N X0)%Z -> bres Iv=0 ->
 exists s',vlow (KE,[hd],q,Iv) p X0=Some s' /\
  (Mg s' (2*m-Z.of_N X0-40) /\ 2*zl s'=4*zl (KE,[hd],q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh CO.
 destruct (mf0_bound q) as (V1 & V2).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 unfold vlow. rewrite CO. cbn [Nat.eqb]. unfold lval. rewrite CO.
 generalize dependent (Z.of_N X0). intros room Hh.
 generalize dependent (mf0Z (Z.of_nat q)). intros v V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V2.
 cbn [Mg] in HM. destruct HM as [Hhd HM]. cbn [hv].
 destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
End lin3xi3_marg.

Module lin3xs8_ladmarg.
(* The units of the ladder move the register and keep its margin (units_h). *)
Import Individual62 lin3e105_skel lin3e714_reserve lin3e714_train lin3e111_marg lin3e123_tg lin3e107_skel lin3e82_word lin3e111_conv lin3b1_jump
 lin3k_phi lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc lin3w58_cell lin3v04_frozen lin3w58_tight lin3e93_sweep lin3w58_marg lin3f14_frozen
 lin3f10_guard lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX lin3e131_foldw.frz1F BQ p4 vmk vtrain vend.
Lemma units_h r X k h w i : forall q c s P, rOK r -> (64<=X)%Z -> X=p4 P -> w+i+1<=P -> 64<=q -> c=1 \/ c=2 -> k=KE ->
 margin r X k h q c s -> exists d,vtrain s (hsL w i)=Some d /\ exists c1,(c1=1 \/ c1=2) /\ margin r X k h (q+i) c1 d.
Proof.
 induction i as [|i IH];intros q c s P R0 X0 EX WP Q Cc -> F.
 - exists s. split;[reflexivity|]. exists c. rewrite Nat.add_0_r. split;[exact Cc|exact F].
 - assert (G:(mkGc KE c q<=Z.of_N (6*lin3e0_fastphi.LpF (w+S i)))%Z) by (destruct Cc;subst c;exact (N2Z.is_nonneg _)).
   destruct (marker_r r X KE h q c s (6*lin3e0_fastphi.LpF (w+S i))%N R0 X0 Q ltac:(discriminate) F G ltac:(rewrite EX;exact (proj2 (lin3e707_train.six_bound (w+S i) P ltac:(lia))))) as (u & Eu & H).
   rewrite lin3e111_int.six_res in H.
   destruct (IH (S q) 2 u P R0 X0 EX ltac:(lia) ltac:(lia) ltac:(right;reflexivity) eq_refl H) as (d & Ed & c1 & C1 & Hd).
   exists d. split;[cbn [vtrain hsL];rewrite Eu;exact Ed|]. exists c1. split;[exact C1|]. replace (q+S i) with (S q+i) by lia. exact Hd.
Qed.
End lin3xs8_ladmarg.
