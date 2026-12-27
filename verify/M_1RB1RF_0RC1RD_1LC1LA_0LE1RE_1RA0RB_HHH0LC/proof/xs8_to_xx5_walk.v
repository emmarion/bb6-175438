(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d28_to_d44_partial e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn
 e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e331_pack_to_pack e33_to_e115_p10 e448_to_f23_slots e477_to_f03_head e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e683_to_e758_ice
 e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e741_to_v11_wordall e77_to_perf_ta e82_to_e90_run e84_to_e714_step e84_to_zq_form
 e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life ex6u_to_xw8_marg f11_to_f80_f12_child f14_to_v07_marg f14_to_v16_word
 f15_to_w59_price m1_to_m2_reent v07_to_xb8_zeron v07_to_xs8_lad v08_to_xs8_ladmarg v16_to_xt6_lser w58_to_xs8_ladfold x48_to_xw8b_two xv3_to_ya5_walk
 xw2_to_xw2_room.
From L3 Require lin3xw8b_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xs8_ladder.
Import List lin3e221_loop lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train lin3e216_room
 lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Lemma bnE_bneed p g : lin3e51_wakef.bchk p g=true -> lin3v07_zero.bnE p=lin3e51_wakef.bneed p.
Proof.
 intro B. unfold lin3e51_wakef.bchk in B. apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ F].
 apply Nat.eqb_eq in F. rewrite lin3e51_wakef.fzcl_eq in F.
 pose proof (lin3e98_frz0.frz_room0 p) as R.
 unfold lin3v07_zero.bnE,lin3e51_wakef.bneed. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Lemma LpN_S w : (Z.of_N (LpN (S w))=4*Z.of_N (LpN w)+1)%Z.
Proof. rewrite !LpN_eq. cbn [lin3k_phi.Lp]. lia. Qed.
Lemma pick (S0 d : Z) w0 : (0<=S0)%Z -> (2*Z.of_N (LpN w0)+S0<d)%Z ->
 (forall w,w0<=w -> (S0+3<=Z.abs (d-2*Z.of_N (LpN w)))%Z) -> forall k, (d<=8*Z.of_N (LpN (w0+k))-S0)%Z ->
 exists w,w0<=w<=w0+k /\ (2*Z.of_N (LpN w)+S0<d<=8*Z.of_N (LpN w)-S0)%Z.
Proof.
 intros SS Lo Ed. induction k as [|k IH];intro Up.
 - exists w0. rewrite Nat.add_0_r in *. split;[clear;lia|split;[exact Lo|exact Up]].
 - pose proof (Ed (w0+S k) ltac:(clear;lia)) as E. destruct (Z_lt_le_dec (2*Z.of_N (LpN (w0+S k))+S0) d) as [C|C].
   + exists (w0+S k). split;[clear;lia|split;[exact C|exact Up]].
   + destruct IH as (w & W1 & W2).
     * replace (w0+S k) with (S (w0+k)) in E,C by (clear;lia). rewrite LpN_S in E,C. clear - E C SS. lia.
     * exists w. split;[clear - W1;lia|exact W2].
Qed.
Lemma poly_BQ w : (Z.of_nat (lin3w58_life.polyL w)+12*Z.of_nat w+13<=BQ w)%Z.
Proof.
Local Transparent lin3e111_marg.BQ.
unfold lin3w58_life.polyL,lin3e111_marg.BQ. cbv zeta. pose proof (lin3e93_sweep.mf_Z w) as Em. lin3e111_marg.polys w. lia. Qed.
(* The short word with any room: the numbers that choose the rung of the ladder. The rest lies between 33 X^2 and 200 X^2, X = 4^PK. *)
Local Opaque lin3e111_marg.BQ.
End lin3xs8_ladder.

Module lin3xw2_kmarg.
(* the register margin through the K1 ladder of lin3xw2_kfold, on every rung w <= p - 1 and for both head digits h.
   Exit KV, digit 1 - h, q + 2p + 6 + h pairs, residue of the gap behind the older word: the same on every rung. *)
Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg
 lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn
 lin3w58_desc lin3w58_marg lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_kfold lin3xw2_marg.
Local Notation mk2Z := lin3e126_foldz.mk2Z.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow vfrzA.
Lemma fz2_mg Hd q Iv X0 m :
 2<=q -> Mg (K1,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N X0)%Z ->
 exists s',fz2 Hd q Iv X0=Some s' /\ (Mg s' (4*m-Z.of_N X0-40) /\ zl s'=4*zl (K1,Hd,q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh.
 destruct (mk2_bound q Hq) as (V1 & V3 & V2 & V4).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 assert (BL:bres Iv<4) by (unfold bres;lia).
 unfold fz2. cbv zeta. unfold lval. generalize dependent (Z.of_N X0). intros room Hh.
 generalize dependent (mk2Z (2*Z.of_nat q) (Z.of_nat q)).
 generalize dependent (mk2Z (2*Z.of_nat q+1) (Z.of_nat q)). intros v2 V3 V4 v1 V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V4 V2.
 destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in HM;[| |contradiction].
 - cbn [hv]. destruct HM as [HM|HM];fin_mg2.
 - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]];[| |(clear - Hhd; lia)];fin_mg2.
Qed.
End lin3xw2_kmarg.

Module lin3xw8_kmarg.
(* Residues of the numbers of the K1 ladder for odd e (k1_res). *)
Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg
 lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn
 lin3w58_desc lin3w58_marg lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_kfold lin3xw2_marg lin3xw2_kmarg lin3xw8_kfold
 lin3xw8_marg.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow vfrzA.
Lemma k1_res p w g1 : k1B p w g1=true -> (rN (ladX p w g1)=1 \/ rN (ladX p w g1)=3) /\ ((ladE p w g1 mod 4=3)%N -> rN (ladX p w g1)=1) /\ rN (ladR p w g1)=0.
Proof.
 intro H. destruct (k1B_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (k1Y_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(ladE p w g1 mod 2=1)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,ladX,ladR. generalize dependent (ladE p w g1). intros e. intros.
 pose proof (N.div_mod e 2 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/2)%N) in *. clearbody d.
 pose proof (N.div_mod d 2 ltac:(lia)) as D2. pose proof (N.mod_lt d 2 ltac:((clear; lia))) as D3.
 set (d0:=(d mod 2)%N) in *. set (d1:=(d/2)%N) in *. clearbody d0 d1. subst e. subst d.
 assert (Dd:d0=0%N \/ d0=1%N) by lia.
 assert (X1:d0=1%N -> ((3*(2*(2*d1+d0)+1)+20) mod 4=1)%N).
 { intros ->. replace (3*(2*(2*d1+1)+1)+20)%N with (1+(3*d1+7)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity. }
 assert (X3:d0=0%N -> ((3*(2*(2*d1+d0)+1)+20) mod 4=3)%N).
 { intros ->. replace (3*(2*(2*d1+0)+1)+20)%N with (3+(3*d1+5)*4)%N by (clear;lia). rewrite N.Div0.mod_add. reflexivity. }
 split;[destruct Dd as [D0|D0];[right;rewrite (X3 D0)|left;rewrite (X1 D0)];reflexivity|]. split.
 - intro M. destruct Dd as [D0|D0];[|rewrite (X1 D0);reflexivity]. exfalso. subst d0.
   replace (2*(2*d1+0)+1)%N with (1+d1*4)%N in M by (clear;lia). rewrite N.Div0.add_mod,N.Div0.mod_mul in M. cbn in M. discriminate M.
 - assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*(2*(2*d1+d0)+1)-20=k*4)%N).
   { destruct Dd as [-> | ->];[exists (6*N.of_nat a-2*LpN w-2*d1-4)%N|exists (6*N.of_nat a-2*LpN w-2*d1-5)%N];(first [clear - B4 D3 E1 Ea PY X1 X3; (clear - E1 Ea; lia) | clear - B4 D3 E1 Ea PY X3; lia | clear - B4 D3 E1 Ea PY X1; lia | lia]). }
   destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
End lin3xw8_kmarg.

Module lin3xw8b_marg.
(* The register margin through the refrozen word at any residue.
   vfrz2_mg, vfrz2_sk : value margin and shape of the residue-2 step (as lin3w58_marg.vfrzN_mg, vfrzN_sk): exit residue 2.
   frzB_k      : the refrozen word met at any residue c < 4;  tail_wordB : lin3xw8_marg.tail_wordR for vtlB, without a residue condition on an empty marker list. *)
Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg
 lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn
 lin3w58_desc lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_marg lin3xw8_fold lin3w58_marg lin3xw8_marg lin3xw8b_two lin3xw8b_tail.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow.
Lemma vfrz2_mg Hd q Iv p g m : 2 <= q -> Mg (KE, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z ->
  nchk p g = true -> Nat.eqb (bres Iv) 2 = true ->
  exists s', vfrz2 (KE, Hd, q, Iv) p g = Some s' /\ (Mg s' (2 * m - Z.of_N (6 * LpN p) - 40) /\ 2 * zl s' = 4 * zl (KE, Hd, q, Iv))%Z.
Proof.
Local Transparent BQ.
intros Hq HM Hm Hh HB HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  pose proof (bres_lt Iv) as BL. unfold vfrz2. cbv zeta. unfold lval. rewrite HB, HL. cbn [andb].
  assert (B13 : bres Iv = 2) by (apply Nat.eqb_eq; exact HL). clear HL.
  generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; rewrite B13; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; rewrite B13; fin_mg2.
Qed.
Lemma vfrz2_sk Hd q Iv p g s' : 1 <= q -> vfrz2 (KE, Hd, q, Iv) p g = Some s' -> hok Hd = true ->
  fits s' (KE, flipH (length Hd), (if Nat.eqb (length Hd) 1 then S q else q), 2).
Proof.
  intros Hq HV HH. unfold vfrz2 in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM. destruct (p4_m4 q Hq) as [e4 Ee].
  destruct (nchk p g && Nat.eqb (bres Iv) 2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO].
  pose proof (bres_lt Iv) as BL.
  assert (B13 : bres Iv = 2) by (apply Nat.eqb_eq; exact CO). clear CO.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH]; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [lia|]);
    clear - LM Ee B13; unfold bres in *; rewrite Ee; generalize dependent (LpN p); intros; lia.
Qed.
Local Opaque BQ vfrz2 vfrzA.
Lemma refrozen_two r X h q p s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 nchk p g=true -> margin r X KE h q 2 s ->
 exists a,vfrz2 s p g=Some a /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 2 a.
Proof.
 intros R0 A Q L U G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B1:bres I=2) by (unfold bokP in R;lia).
 destruct (vfrz2_mg Hd q I p g m ltac:(lia) M B L G ltac:(rewrite B1;reflexivity)) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. split;[exact E|]. split.
 - pose proof (vfrz2_sk Hd q I p g a ltac:(lia) E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
(* the refrozen word met at any residue c < 4: exit residue 2 for even c, 0 for odd c *)
Lemma frzB_k r X h q p s g c : h<=1 -> 1<=p -> c<4 ->
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z -> (bnE p<=g)%N ->
 margin r X KE h q c s ->
 exists a,vfrzB s p g=Some a /\ margin r X KE (1-h) (q+h) (if Nat.even c then 2 else 0) a.
Proof.
 intros H1 P1 C R0 A Q L U G F. pose proof F as (F1 & _). destruct s as [[[j Hd] v] I] eqn:Es. destruct F1 as (_ & Len & _ & RB).
 assert (Bc:bres I=c) by (unfold bokP in RB;lia).
 destruct (Nat.eq_dec c 2) as [->|C2].
 - assert (NC:nchk p g=true) by (unfold nchk;apply andb_true_iff;split;[apply Nat.leb_le;lia|apply N.leb_le;exact G]).
   destruct (refrozen_two r X h q p _ g R0 A Q L U NC F) as (a & E & M). exists a. unfold vfrzB. rewrite Bc. split;[exact E|].
   destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
 - destruct (frzA_kR r X h q p _ g c H1 P1 ltac:(lia) R0 A Q L U G F) as (a & E & M). exists a. unfold vfrzB.
   replace (Nat.even c) with (Nat.eqb c 0) by (destruct c as [|[|[|[|c]]]];try reflexivity;lia).
   replace (Nat.eqb (bres I) 2) with false by (symmetry;apply Nat.eqb_neq;lia). exact (conj E M).
Qed.
Theorem tail_wordB r P w h q c a ms X0 i R Pw g : (ms=[] /\ c<4 /\ i=0) \/ (ms=hsL w (i-1)++[X0] /\ 1<=i /\ (c=1 \/ c=2) /\ (rN X0=1 \/ rN X0=3) /\ w+i<=P) ->
 h<=1 -> rOK r -> 128<=P -> 1<=w<=P -> 1<=Pw<=P -> 64<=q -> q+i+w+Pw+3<=limit P ->
 (Z.of_N X0<=64*p4 P)%Z -> (BQ (q+i)<=Z.of_N (6*LpN w))%Z -> (Z.of_N (6*LpN w)+40<=32*p4 P)%Z ->
 (BQ (q+i+h+w)<=Z.of_N R<=64*p4 P)%Z -> rN R=0 -> (BQ (q+i+h+w+2+Pw)<=Z.of_N g<=64*p4 P)%Z ->
 margin r (p4 P) KE h q c a ->
 exists t,vtlB a ms w (bnE w+R) Pw g=Some t /\ margin r (p4 P) KV (1-h) (q+i+h+w+Pw+5) (rN g) t.
Proof.
 intros MS H1 R0 L W PW Q U SX B1 S2 B3 R4 B5 H. pose proof (big_price _ L) as X.
 assert (T:exists b c0,c0<4 /\ vtrain a ms=Some b /\ margin r (p4 P) KE h (q+i) c0 b).
 { destruct MS as [(-> & C & ->)|(-> & I1 & C & RX & WI)].
   - exists a,c. rewrite Nat.add_0_r. split;[exact C|]. split;[apply train_nil|exact H].
   - destruct (lin3xs8_ladmarg.units_h r (p4 P) KE h w (i-1) q c a P R0 X eq_refl ltac:(lia) Q C eq_refl H) as (a1 & E1 & c1 & C1 & M1).
     destruct (marker_r r (p4 P) KE h (q+(i-1)) c1 a1 X0 R0 X ltac:(lia) ltac:(discriminate) M1 ltac:(destruct C1 as [->| ->];exact (N2Z.is_nonneg _)) SX) as (b & E2 & M2).
     exists b,(rN X0). split;[lia|]. split.
     + rewrite (train_snoc _ _ _ _ E1). exact E2.
     + replace (q+i) with (S (q+(i-1))) by lia. exact M2. }
 destruct T as (b & c0 & C0 & Eb & Mb).
 destruct (frzB_k r _ h (q+i) w b (bnE w+R)%N c0 H1 ltac:(lia) C0 R0 X ltac:(lia) B1 S2 ltac:(lia) Mb) as (e & Ee & He).
 assert (Un:exists d,vtrain e (dtsN w)=Some d /\ margin r (p4 P) KE (1-h) (q+i+h+w) 2 d).
 { destruct (Nat.even c0).
   - exact (units_two r P (1-h) (q+i+h) e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) He).
   - exact (units_from r P (1-h) (q+i+h) 0 e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He). }
 destruct Un as (d & Ed & Hd).
 destruct (end_false r _ (1-h) (q+i+h+w) d R R0 X ltac:(lia) B3 Hd) as (u & Eu & Hu). rewrite R4 in Hu.
 destruct (units_k r P (1-h) (q+i+h+w+2) u Pw R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (1-h) (q+i+h+w+2+Pw) v g R0 X ltac:(lia) B5 Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vtlB. rewrite Eb,Ee,Ed. replace (bnE w+R-bnE w)%N with R by lia. rewrite Eu,Ev. exact Et.
 - replace (q+i+h+w+Pw+5) with (q+i+h+w+2+Pw+3) by lia. exact Ht.
Qed.
End lin3xw8b_marg.

Module lin3xw8b_k1.
(* The K1 ladder on every rung w <= p - 1 for every odd e, motion and register margin. At w = p - 1 with e = 1 mod 4 the first blank 3 e + 20 has residue
   3 and the register enters the refrozen word on KE at residue 2 (lin3xw8b_two); its exit residue there is 2 instead of 0, and the train behind makes it
   2 on every rung.
   kfirst_two : the first event with the residue c1 = 2 allowed. k1T_motion : StepB; k1T_word : exit KV, digit 1 - h, q + h + 2p + 6 pairs, residue of
   the last gap: the same exit on all rungs. *)
Import Lia lin3c2_coll lin3d25_train lin3e0_fastphi lin3e17_val lin3e50_btrain lin3e105_skel lin3e107_cfold lin3e111_conv lin3e758_cash lin3e758_atom
 lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3v07_zero lin3w58_frzn lin3w58_desc lin3w58_cell
 lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold lin3e126_frz2 lin3e126_foldz lin3xw2_touch
 lin3xw2_wake lin3xw2_fold Individual62 ES_v3 lin3d14_kappa lin3s7_blk lin3c1_entry lin3e51_wake lin3e51_vb lin3e93_frz lin3s3_fdesc lin3e136_gap
 lin3e136_frz lin3e98_frz0 lin3w58_life lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok
 lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0
 lin3e93_sweep lin3e107_frzv List Arith NArith ZArith Bool lin3xw2_kfold lin3xw2_tail lin3xw8b_two lin3xw8b_tail ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA vfrzB.
Section Fold.
Import lin3xw8_kfold.
Definition vk1T (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vfk s (kN p w g1) with None => None | Some a => vtlB a (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1)) end
  else None.
Theorem k1T_motion s p w g1 g2 t : vk1T s p w g1 g2 = Some t -> StepB s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vk1T. intro H.
  destruct (k1B p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vfk s _) as [a|] eqn:E1; [|discriminate].
  pose proof (k1_first s p w g1 g2 a CB CG E1) as F1.
  pose proof (first_join _ _ _ _ _ _ _ F1 (vtlB_okL _ _ _ _ _ _ _ H)) as SL.
  destruct (vtlB_split _ _ _ _ _ _ _ H) as (u & v & S1 & RK & E6 & E7).
  split; [|exact SL]. split; [exact (lin3f79_base.StepOKL_weak _ _ _ _ SL)|]. intro A.
  assert (U : valid u).
  { destruct A as (W & G & R). destruct (F1 W G R) as (R1 & _). destruct (R1 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _).
    destruct (S1 W1 G1 HR1 0inf 0 0inf) as (W2 & G2 & n2 & HR2 & _). exists W2, G2. exact HR2. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (end_rank _ _ _ _ E7) as T7.
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vfk in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold fz2 in E1; cbv zeta in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL). destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & HE & Eg).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (cell_rate p) as C1. pose proof (cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite LpF_eq in Eg.
      assert (Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by (clear - Eg H0 HE Hp Hw; lia); reflexivity).
      generalize dependent (ladE p w g1). intros. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) E7) WP).
Qed.
End Fold.
Import List Arith Lia NArith ZArith Bool Individual62 ES_v3 lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold
 lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen
 lin3v04_frozen lin3v07_zero lin3v07_marg lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold
 lin3xw2_kfold lin3xw2_marg lin3xw2_kmarg lin3xw8_kfold lin3xw8_marg ListNotations lin3xw8_kmarg lin3xw8b_marg.
Local Open Scope nat_scope.
Local Opaque BQ lin3xi3_cell.vlow.
Lemma kfirst_two r X h q c s X0 c1 : h<=1 -> rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z ->
 rN X0=S c1 -> c1<=2 -> c=0 \/ c=2 \/ c=4 -> margin r X K1 h q c s ->
 exists a,vfk s X0=Some a /\ margin r X KE h (S q) c1 a.
Proof.
 intros H1 R0 A Q L U RX C1 Cc F. destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & Len & -> & R).
 assert (BL:bres I<4) by (unfold bres;lia).
 assert (B02:Nat.even (bres I)=true) by (unfold bokP in R;destruct (bres I) as [|[|[|[|b]]]];try reflexivity;exfalso;lia).
 destruct (fz2_mg Hd q I X0 m ltac:(lia) M B L) as (a & E & HM & HT). exists a. unfold vfk. rewrite B02. split;[exact E|]. split.
 - assert (Br:bres (4*I+2-(Z.of_N X0-3))=c1).
   { unfold bres. pose proof RX as RY. unfold rN in RY. assert (Rz:(Z.of_N X0 mod 4=Z.of_nat (S c1))%Z) by (change 4%Z with (Z.of_N 4);rewrite <-N2Z.inj_mod;lia).
     pose proof (Z.div_mod (Z.of_N X0) 4 ltac:(lia)) as DM. rewrite Rz in DM.
     replace (-(4*I+2-(Z.of_N X0-3)))%Z with (Z.of_nat c1+(Z.of_N X0/4-I-1)*4)%Z by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. (clear - RY Rz; lia). }
   unfold fz2 in E. cbv zeta in E. unfold fits,bokP.
   destruct Hd as [|hd [|hd2 Hd]];cbn [length] in Len;[| |lia];lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];
    (split;[reflexivity|]);(split;[lia|]);(split;[reflexivity|]);left;(split;[lia|exact Br]).
 - eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem k1T_word r P p w h q c s g1 g2 : h<=1 ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> k1B p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (kN p w g1))%Z -> (BQ (q+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+h+p)<=Z.of_N (ladR p w g1))%Z ->
 (BQ (q+h+2*p+3)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z -> c=0 \/ c=2 \/ c=4 ->
 margin r (p4 P) K1 h q c s ->
 exists a,vk1T s p w g1 g2=Some a /\ margin r (p4 P) KV (1-h) (q+h+2*p+6) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx R0 L J Q U CB CG BZ Bx BR Bg Cc H. pose proof (big_price _ L) as X.
 destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (k1_res p w g1 CB) as (RX & RX3 & RR). destruct (k1Y_eq p w g1 CB) as (PY & _).
 assert (SZ:(Z.of_N (kN p w g1)+40<=32*p4 P /\ Z.of_N (ladX p w g1)<=64*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\ Z.of_N (ladR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (lin3k_phi.Lp p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3e136_gap.p4_Lp).
   assert (L3:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   assert (L4:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by (clear - Hp Hw RX3; lia);reflexivity).
   destruct (deep_L w (p-1-w)) as (l3 & Lw1 & Lw2). replace (w+(p-1-w)) with (p-1) in Lw1 by (clear - Hp Hw RX3; lia).
   pose proof (LpN_eq (p-1)). pose proof (LpN_eq (p+1)). pose proof (LpN_eq w). pose proof (lin3c2_phi.Lp_ge5 p ltac:((clear - Hp Hw; lia))).
   clear H R0 BZ Bx BR Bg CB CG Cc U Q RX RX3 RR Hx. unfold kN. unfold ladX,ladR in *. generalize dependent (ladE p w g1). intros. destruct (Nat.eqb (S w) p);(first [clear - E2 H0 H1 L3 L4 M PY; lia | clear - E2 H1 L3 M PY; lia | lia]). }
 destruct SZ as (S1 & S2 & S3 & S4).
 set (c1:=rN (kN p w g1)-1).
 assert (RC:rN (kN p w g1)=S c1 /\ c1<=2 /\ (unit -> S w<>p -> c1=1)).
 { unfold c1,kN. destruct (Nat.eqb (S w) p) eqn:Ew.
   - apply Nat.eqb_eq in Ew. destruct RX as [-> | ->];(split;[(clear; lia)|split;[(clear; lia)|intros _;(clear - Ew; lia)]]).
   - assert (E2:rN (6*LpN (p-1))=2) by (unfold rN;pose proof (LpN_m4 (p-1)) as LM;rewrite N.Div0.mul_mod,LM;reflexivity). rewrite E2. split;[(clear - RX3; lia)|split;[(clear; lia)|intros _ _;(clear - RX3; lia)]]. }
 destruct RC as (RZ & C2 & C1).
 destruct (kfirst_two r _ h q c s (kN p w g1) c1 Hx R0 X Q BZ S1 RZ C2 Cc H) as (a & Ea & Ma).
 destruct (tail_wordB r P w h (S q) c1 a (kM p w g1) (ladX p w g1) (p-1-w) (ladR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try (first [clear - Hp Hw J Q U; lia | clear; lia | clear - Hp Hw J; lia | clear - J; lia | clear - Q; lia | clear - Hp Hw U; lia | clear - Hp Hw J Q; lia | clear - J Q; lia | clear - Hp J Q U; lia | lia]).
 - unfold kM. destruct (Nat.eqb (S w) p) eqn:E;[left;apply Nat.eqb_eq in E;repeat split;(first [clear - C2 E Hw RX3 c1; lia | clear - C2 c1; lia | clear - E Hw RX3; lia | lia])|right;apply Nat.eqb_neq in E].
   replace (p-1-w-1) with (p-2-w) by (clear - E Hp Hw RX3; lia). rewrite (C1 tt E). repeat split;try (first [clear - E Hp Hw J L RX RX3; lia | clear - E Hp Hw RX3; lia | clear; lia | clear - E Hp RX RX3; lia | clear - E Hp J L; lia | lia]);exact RX.
 - replace (S q+(p-1-w)) with (q+(p-w)) by (clear - Hp Hw RX3; lia). exact Bx.
 - replace (S q+(p-1-w)+h+w) with (q+h+p) by (clear - Hp Hw RX3; lia). split;[exact BR|exact S4].
 - replace (S q+(p-1-w)+h+w+2+(p+1)) with (q+h+2*p+3) by (clear - Hp Hw RX3; lia). exact Bg.
 - exists t. split.
   + unfold vk1T. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (S q+(p-1-w)+h+w+(p+1)+5) with (q+h+2*p+6) in Mt by (clear - Hp Hw RX3; lia). exact Mt.
Qed.
End lin3xw8b_k1.

Module lin3xx5_room.
(* The short word with too little room, with a margin that is polynomial in P0K.  X = 4^PK, p = 2 PK + 2.
   rungMarg   : 2048 (ceiling + 2)^4, ceiling = (4 P0K + 16)^2: every pair count the reading meets has BQ <= rungMarg (marg_BQ), and rungMarg <= 4^P0K (marg_p4).
   rungOKm    : on the ladder with the margin rungMarg: d = need - rest on a rung w, 2 LpN w + M < d <= 8 LpN w - M, |d - 5 LpN w| >= M + 3.
   rung_readm : the short word and the older word read under rungOKm: the same exit (KV, digit x, residue of the older word's gap).
   The level is a variable. *)
Import lin3e221_loop lin3m2_ahalf lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train
 lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation StepB := lin3xt6_core.StepB.
Local Opaque lin3e111_marg.BQ p4.
Definition rungMarg ka : Z := (2048*(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z.
Lemma marg_BQ ka y : y<=lin3e707_train.ceiling ka -> (BQ y<=rungMarg ka)%Z.
Proof.
 intro Y. pose proof (lin3e123_tg.BQ_poly y) as B. unfold rungMarg.
 assert ((Z.of_nat y+2)^4<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma marg_100 ka : (100<=rungMarg ka)%Z.
Proof. unfold rungMarg. assert (16<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (change 16%Z with (2^4)%Z;apply Z.pow_le_mono_l;lia). lia. Qed.
Lemma marg_p4 ka : 3<=ka -> (rungMarg ka<=p4 (P0K ka))%Z.
Proof.
 intro K. destruct (lin3e707_token.large_scale ka K) as (Big & _). unfold rungMarg,lin3e707_train.ceiling. set (p:=P0K ka) in *. clearbody p.
 pose proof (Nat.div_mod p 2 ltac:(lia)). pose proof (Nat.mod_upper_bound p 2 ltac:(lia)). set (x:=(p/2)%nat).
 pose proof (lin3e123_tg.pow4_grow x ltac:(unfold x;lia)) as A.
 change (2^43)%Z with 8796093022208%Z in A.
 pose proof (lin3e707_cost.half_square p) as D. fold x in D.
 set (q:=((4*p+16)^2)%nat).
 assert (L:(Z.of_nat q+2<=100*(Z.of_nat x+2)^2)%Z).
 { assert (T:(4*p+16+1<=10*(x+2))%nat) by (unfold x;lia). unfold q. rewrite Nat.pow_2_r. rewrite Nat2Z.inj_mul.
   assert (S1:((Z.of_nat (4*p+16)+1)^2<=(10*(Z.of_nat x+2))^2)%Z) by (apply Z.pow_le_mono_l;lia).
   clear A D. set (z:=Z.of_nat (4*p+16)) in *. (clear - Big H S1 T x z; nia). }
 assert (B:((Z.of_nat q+2)^4<=(100*(Z.of_nat x+2)^2)^4)%Z) by (apply Z.pow_le_mono_l;lia).
 assert (C:(0<=(Z.of_nat x+2)^4)%Z) by (apply Z.pow_nonneg;lia).
 assert (Sq:((8796093022208*(Z.of_nat x+2)^4)*(8796093022208*(Z.of_nat x+2)^4)<=2*p4 x*(2*p4 x))%Z) by (apply Z.mul_le_mono_nonneg;(clear - A Big H H0 q x;lia)).
 replace ((100*(Z.of_nat x+2)^2)^4)%Z with (100000000*((Z.of_nat x+2)^4*(Z.of_nat x+2)^4))%Z in B by ring.
 replace (2*p4 x*(2*p4 x))%Z with (4*(p4 x*p4 x))%Z in Sq by ring.
 rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
(* the rung condition with the margin rungMarg in place of 4^P0K: everything after the mod-4 condition *)
Definition rungNm ka (b:bool) (rest:Z) : Prop := exists w,P0K ka+2<=w<=lin3xw2_room.topB b (2*PK ka+2) /\ let d:=(Z.of_N (lin3xw2_room.needB b (2*PK ka+2))-rest)%Z in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z /\ (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z.
Definition rungOKm ka b (rest:nat) : Prop := rest mod 4=3 /\ rungNm ka b (Z.of_nat rest).
Local Notation short_d := lin3xw2_room.short_d.
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation testB := lin3xw2_room.testB.
Lemma rung_testm ka b w rest : 3<=ka -> rest mod 4=3 -> P0K ka+2<=w<=topB b (2*PK ka+2) -> let d:=short_d ka b rest in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z -> (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z ->
 testB b (2*PK ka+2) w (N.of_nat rest)=true /\ (Z.of_N (N.of_nat rest+8*LpN w-needB b (2*PK ka+2))=8*Z.of_N (LpN w)-d)%Z.
Proof.
 intros K M4 W d Hd H5. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 destruct (lin3v08_word.short_word_cost ka K) as (_ & _ & N1 & _ & N2).
 assert (Nm:(Z.of_N (needB b (2*PK ka+2)) mod 4=0)%Z) by (destruct b;[exact N1|exact N2]). clear N1 N2.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (W0:2<=w /\ w<=2*PK ka+2 /\ (b=true -> S w<=2*PK ka+2)) by (unfold topB in W;destruct b;repeat split;try (intros;discriminate);lia).
 assert (Bw:(BQ w<=rungMarg ka)%Z) by (apply marg_BQ;unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;nia). pose proof (marg_p4 ka K) as MP4. pose proof (marg_100 ka) as M100.
 pose proof (lin3xs8_ladder.poly_BQ w) as Po.
 set (nd:=needB b (2*PK ka+2)) in *.
 assert (E:(Z.of_N (N.of_nat rest+8*LpN w-nd)=8*Z.of_N (LpN w)-d)%Z /\ (nd<=N.of_nat rest+8*LpN w)%N) by (unfold d,short_d in *;fold nd in Hd,H5|-*;split;(clear - Big Bw H5 Hd Po W nd;lia)).
 destruct E as (E & Nd). split;[|exact E].
 assert (R3:((N.of_nat rest+8*LpN w-nd) mod 4=3)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,E. unfold d,short_d. fold nd. pose proof (Nat.div_mod_eq rest 4) as D. rewrite M4 in D.
   pose proof (Z.div_mod (Z.of_N nd) 4 ltac:(discriminate)) as D2. rewrite Nm in D2.
   replace (8*Z.of_N (LpN w)-(Z.of_N nd-Z.of_nat rest))%Z with (3+(2*Z.of_N (LpN w)-Z.of_N nd/4+Z.of_nat (rest/4))*4)%Z by lia.
   rewrite Z.mod_add by discriminate. reflexivity. }
 assert (R2:((N.of_nat rest+8*LpN w-nd) mod 2=1)%N).
 { clear - R3. generalize dependent (N.of_nat rest+8*LpN w-nd)%N. intros e R3. pose proof (N.div_mod e 4 ltac:(discriminate)) as D. rewrite R3 in D. rewrite D.
   replace (4*(e/4)+3)%N with (1+(2*(e/4)+1)*2)%N by lia. rewrite N.Div0.mod_add. reflexivity. }
 assert (Core:(N.leb (N.of_nat (lin3w58_life.polyL w)+12*N.of_nat w) (2*(N.of_nat rest+8*LpN w-nd)) &&
   (N.leb (N.of_nat rest+8*LpN w-nd+12) (3*LpN w) || (N.leb (3*LpN w+5*N.of_nat w) (N.of_nat rest+8*LpN w-nd) && N.leb (N.of_nat rest+8*LpN w-nd+11) (6*LpN w))))%bool=true).
 { clear R2. generalize dependent (N.of_nat rest+8*LpN w-nd)%N. intros e E R3. generalize dependent (lin3w58_life.polyL w). intros pol Po.
   clearbody d. clear - Hd H5 Bw Po E.
   replace (N.leb (N.of_nat pol+12*N.of_nat w) (2*e)) with true by (symmetry;apply N.leb_le;lia).
   cbn [andb]. apply orb_true_iff. destruct (Z_lt_le_dec d (5*Z.of_N (LpN w))) as [C|C].
   - right. apply andb_true_iff. split;apply N.leb_le;lia.
   - left. apply N.leb_le. lia. }
 apply andb_true_iff in Core as [Co1 Co2]. apply N.leb_le in Nd. destruct W0 as (W0 & W1 & W2).
 assert (L0:(2<=?w)=true) by (apply Nat.leb_le;exact W0). assert (L1:(w<=?2*PK ka+2)=true) by (apply Nat.leb_le;exact W1).
 unfold testB,nd,needB in *. destruct b.
 - assert (L2:(S w<=?2*PK ka+2)=true) by (apply Nat.leb_le;exact (W2 eq_refl)).
   unfold lin3xw8_kfold.k1B,lin3xs8_ladfold.ladE. cbv zeta. rewrite R2,L0,L2,Nd,Co1,Co2. reflexivity.
 - unfold lin3xw8_fold.kwB,lin3xw2_fold.keE. cbv zeta. rewrite R2,L0,L1,Nd,Co1,Co2. reflexivity.
Qed.
Theorem rung_readm r ka b x q s rest G0 : let p:=2*PK ka+2 in let Y:=p4 (upperP ka) in
 x<=1 -> rOK r -> 3<=ka -> rungOKm ka b rest -> lin3f15_child.rearPrice ka G0 -> 64<=q -> q+2*p+8<=lin3e707_train.ceiling ka ->
 (if b then margin r Y K1 (1-x) q 0 s else margin r Y KE x q 0 s) ->
 exists obj len a,StepB s obj len a /\ margin r Y KV x (q+2*p+6+(if b then 1-x else 1)) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) a /\
  forall Z,obj Z=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z.
Proof.
 intros p Y X1 R0 K (M4 & w & W & Hd & H5) (Bc & Wlo & Whi) Q64 Qc M. cbv zeta in Hd,H5. fold (short_d ka b rest) in Hd,H5.
 destruct (rung_testm ka b w rest K M4 W Hd H5) as (TB & Ee). fold p in TB,Ee,W.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (Wp:w<=p) by (unfold topB in W;destruct b;(first [clear - Big PKe W p; lia | clear - W p; lia | lia])).
 set (P:=upperP ka) in *. set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia). rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (lin3xs8_ladder.bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 assert (Ce:(4*P0K ka+16)^2=lin3e707_train.ceiling ka) by (rewrite Cl,Nat.pow_2_r;lia).
 assert (SC:forall y,y<=q+2*p+8 -> (BQ y<=rungMarg ka)%Z).
 { intros y Hy. apply marg_BQ. clear - Hy Qc p;lia. }
 pose proof (marg_p4 ka K) as MP4. pose proof (marg_100 ka) as M100.
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;unfold P in *;lia).
 assert (L6:forall y,P0K ka+1<=y -> (4*p4 (P0K ka)<=Z.of_N (3*LpN y)+1)%Z).
 { intros y Hy. pose proof (lin3e17_law.LpN_Z y) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 _ _ Hy) as Cy. replace (P0K ka+1) with (S (P0K ka)) in Cy by lia. rewrite lin3e213_train.fourS in Cy. lia. }
 pose proof (lin3e111_conv.p4_pos (P0K ka)) as PP.
 assert (PB:(100<=p4 (P0K ka))%Z).
 { pose proof (lin3e216_room.compare_p4 4 (P0K ka) ltac:(lia)) as C4. rewrite (p4_eq 4) in C4. change (4^Z.of_nat 4)%Z with 256%Z in C4. lia. }
 pose proof (L6 w ltac:(lia)) as L6a. pose proof (L6 (p-1) ltac:(unfold p;(clear - Big PKe;lia))) as L6b. pose proof (L6 p ltac:(unfold p;lia)) as L6c.
 assert (L4:(Z.of_N (LpN (p+1))=4*Z.of_N (LpN p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3xs8_ladder.LpN_S).
 assert (Lww:(Z.of_N (LpN w)<=Z.of_N (LpN p))%Z).
 { destruct (lin3xs8_ladfold.deep_L w (p-w)) as (l3 & Lw1 & _). replace (w+(p-w)) with p in Lw1 by (clear - C1 Ee H5 Hd L6a M100 P PB Wlo Wp g1 g2 p; lia). rewrite !LpN_eq. lia. }
 assert (Lim:q+2*p+8<=lin3e714_train.limit P).
 { unfold lin3e714_train.limit. rewrite UPe,Nat.pow_2_r. unfold p in *. rewrite PKe in *. (clear - Big Ce Cl Q64 Qc; nia). }
 assert (Gb:(p4 P<=Z.of_N (g2-lin3v07_zero.bnE (p+1))<=64*p4 P)%Z) by (rewrite EB;split;[exact Wlo|exact Whi]).
 set (e:=(g1+8*LpN w-needB b p)%N) in *. set (d:=short_d ka b rest) in *.
 assert (Eb1:(rungMarg ka<=Z.of_N e<=6*Z.of_N (LpN w)-rungMarg ka)%Z) by (clear - C1 Ee Gb H5 Hd L6a M100 P PB Wlo d e g1 g2 p;lia).
 assert (Tape:forall Z,lin3xs8_ladfold.ladO p g1 g2 Z=WOv (p+1) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z).
 { intro Z0. unfold lin3xs8_ladfold.ladO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
   replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
   rewrite lin3e77_real.WOv_fzB by (clear - p;lia). replace (p+1) with (S p) by lia. rewrite lin3e77_real.WOv_fzB by (unfold p;(clear - Big PKe;lia)). reflexivity. }
 rewrite <-EB. fold g2. exists (lin3xs8_ladfold.ladO p g1 g2),(lin3xs8_ladfold.ladL p g1 g2).
 unfold testB,needB in *. unfold Y in *. destruct b.
 - destruct (lin3xw8b_k1.k1T_word r P p w (1-x) q 0 s g1 g2 ltac:((clear - C1 Eb1 Ee Gb H5 L6a M100 P PB Wlo d e g1 g2 p; lia)) R0 ltac:(unfold P in *;(clear - Big PKe UPe; lia)) ltac:(unfold P,p in *;(clear - Big PKe UPe; lia)) Q64 Lim TB Hg2) as (a & V & Ma).
   + pose proof (SC q ltac:(clear - Big Ep PKe p;lia)). unfold lin3xw2_kfold.kN,lin3xs8_ladfold.ladX,lin3xs8_ladfold.ladE. fold e. destruct (Nat.eqb (S w) p);(clear - Eb1 Ee H H5 Hd L6a L6b M100 MP4 PB d e g1 p;lia).
   + pose proof (SC (q+(p-w)) ltac:(clear - Big Ep PKe p;lia)). clear - Eb1 Ee H H5 Hd L6a PB d e g1 p;lia.
   + pose proof (SC (q+(1-x)+p) ltac:(clear - Big Ep PKe p;lia)). unfold lin3xs8_ladfold.ladR,lin3xs8_ladfold.ladE. fold e. (clear - C1 Eb1 Ee Gb H H5 Hd L4 L6a L6c Lww M100 P PB Wlo d e g1 g2 p; lia).
   + pose proof (SC (q+(1-x)+2*p+3) ltac:(clear - C1 Eb1 Ee Gb H5 L6a M100 P PB Wlo d e g1 g2 p;lia)). clear - C1 EB Eb1 Ee Gb H H5 L6a M100 MP4 P PB Wlo d e g1 g2 p;lia.
   + left. reflexivity.
   + exact M.
   + exists a. split;[exact (lin3xw8b_k1.k1T_motion _ _ _ _ _ _ V)|]. split;[|exact Tape].
     replace (1-(1-x)) with x in Ma by (clear - C1 Eb1 Ee Gb H5 L6a M100 P PB Wlo X1 d e g1 g2 p; lia). replace (q+2*p+6+(1-x)) with (q+(1-x)+2*p+6) by lia. exact Ma.
 - destruct (lin3xw8_marg.kw_word r P p w x q s g1 g2 X1 R0 ltac:(unfold P in *;(clear - Big PKe UPe;lia)) ltac:(unfold P,p in *;(clear - Big PKe UPe;lia)) Q64 Lim TB Hg2) as (a & V & Ma).
   + pose proof (SC q ltac:(clear - Big Ep PKe p;lia)). unfold lin3xw2_fold.keZ,lin3xw2_fold.keX,lin3xw2_fold.keE. fold e. destruct (Nat.eqb w p);(clear - Eb1 Ee H H5 Hd L6a L6c M100 MP4 PB d e g1 p;lia).
   + pose proof (SC (q+x+(p-w)) ltac:(clear - Big Ep PKe W X1 p;lia)). clear - Eb1 Ee H H5 Hd L6a PB d e g1 p;lia.
   + pose proof (SC (q+1+p) ltac:(lia)). unfold lin3xw2_fold.keR,lin3xw2_fold.keE. fold e. (clear - C1 Eb1 Ee Gb H H5 Hd L4 L6a L6c Lww M100 P PB Wlo d e g1 g2 p; lia).
   + pose proof (SC (q+2*p+4) ltac:(lia)). clear - C1 EB Eb1 Ee Gb H H5 L6a M100 MP4 P PB Wlo d e g1 g2 p;lia.
   + exact M.
   + exists a. split;[exact (lin3xw8_fold.kw_motion _ _ _ _ _ _ V)|]. split;[|exact Tape].
     replace (q+2*p+6+1) with (q+2*p+7) by lia. exact Ma.
Qed.
(* the need in units of X^2 = 16^PK, and the cuts 2-adically *)
Lemma need_form ka b : 3<=ka -> let X:=(4^Z.of_nat (PK ka))%Z in let top:=topB b (2*PK ka+2) in
 exists de,(Z.of_N (needB b (2*PK ka+2))=8*Z.of_N (LpN top)+de /\ 3*Z.of_N (LpN top)+1=16*lin3xw2_room.unitB b*(X*X) /\ -(10*Z.of_nat (PK ka)+22)<=de<=1)%Z.
Proof.
 intros K X top. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (Nd:(8*Z.of_N (LpN top)-5*Z.of_nat (2*PK ka+2)-12<=Z.of_N (needB b (2*PK ka+2))<=8*Z.of_N (LpN top)+1)%Z).
 { destruct (lin3w58_band.fzcl_m4 (2*PK ka+2) ltac:(lia)) as (z & Ez & Bz). unfold needB,top,topB. destruct b.
   - unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,Ez. rewrite !LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2-1)). lia.
   - pose proof (lin3e98_frz0.frz_room0 (2*PK ka+2)) as R0. rewrite <-lin3e51_wakef.fzcl_eq,Ez in R0. unfold lin3v07_zero.bnE. rewrite LpN_eq. pose proof (lin3d18_late.Lp_ge (2*PK ka+2)). lia. }
 exists (Z.of_N (needB b (2*PK ka+2))-8*Z.of_N (LpN top))%Z. split;[lia|]. split;[|lia].
 pose proof (lin3e17_law.LpN_Z top) as Lz. unfold top,topB,lin3xw2_room.unitB,X in *. destruct b.
 - replace (Z.of_nat (S (2*PK ka+2-1))) with (2+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by lia. change (4^2)%Z with 16%Z in Lz. lia.
 - replace (Z.of_nat (S (2*PK ka+2))) with (3+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by lia. change (4^3)%Z with 64%Z in Lz. lia.
Qed.
Lemma cut_form w s : (0<=s)%Z -> (s+3<=2*Z.of_nat w+2)%Z -> exists be,(3*Z.of_N (LpN w)=8*2^s*be-1)%Z.
Proof.
 intros S0 Sw. pose proof (lin3e17_law.LpN_Z w) as Lz. exists (2^(2*Z.of_nat w+2-s-3))%Z.
 replace (4^Z.of_nat (S w))%Z with (2^(2*Z.of_nat w+2))%Z in Lz.
 - replace (8*2^s*2^(2*Z.of_nat w+2-s-3))%Z with (2^(3+s+(2*Z.of_nat w+2-s-3)))%Z by (rewrite !Z.pow_add_r by lia;reflexivity).
   replace (3+s+(2*Z.of_nat w+2-s-3))%Z with (2*Z.of_nat w+2)%Z by ring. lia.
 - change 4%Z with (2^2)%Z. rewrite <-Z.pow_mul_r by lia. f_equal. lia.
Qed.
End lin3xx5_room.

Module lin3xx5_walk.
(* from the finished trail through both frozen words under lin3xx5_room.rungOKm (margin rungMarg). *)
Import List lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core lin3xu4_walk lin3xw2_room lin3xw2_walk lin3xx5_room.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation seriesW := lin3f11_walk.seriesW.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem rung_walkm r k x f w0 t u n v os g rest G0 d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> lin3xx5_room.rungOKm k (lastSide f u) rest -> lin3f15_child.rearPrice k G0 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+4*PK k+12+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) KV x q (rN (N.of_nat G0-bneed (2*PK k+3))) e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (2*PK k+3) *> [S0]^^rest *> den (lin3f01_enter.olderRuns k G0 Rr) 0inf ->
    den (runsL k os (trailRuns ([]++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bg Res RO RP D0.
 destruct (large_scale k K) as (Big & B1 & B2). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 destruct (lin3xw2_walk.to_word r k x f w0 t u n v [] (2*PK k+2) os g d0 ltac:(cbn [length];lia) ltac:(lia) X01 Xf R0 R1 K Ser (conj U4 Ub) (conj N1 Tb) T8 (conj W0l W0h) Bv (Forall_nil _) Bg Res D0)
  as (qe & o1 & l1 & e1 & S1 & Qe & Me & Eq). cbv zeta in Qe,Me. cbn [length] in Qe. set (b:=lastSide f u) in *.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)) by (rewrite PKe;pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub);lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256) by (unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia).
 assert (B3:(if b then 0 else 1-x)<=1) by (destruct b;(clear;lia)).
 destruct (lin3xx5_room.rung_readm (r+1) k b x qe e1 rest G0 X01 (proj1 R1) K RO RP ltac:(lia) ltac:(lia) Me) as (o2 & l2 & a & S2 & Ma & Tp2).
 exists (qe+2*(2*PK k+2)+6+(if b then 1-x else 1)). do 2 eexists. exists a. split;[exact (StepB_trans _ _ _ _ _ _ _ S1 S2)|].
 split;[clear -Qe X01;destruct b;lia|]. split;[exact Ma|].
 intros R Rr HR. cbv beta. rewrite (Eq R),HR,Tp2,lin3f01_enter.older_runs. reflexivity.
Qed.
End lin3xx5_walk.
