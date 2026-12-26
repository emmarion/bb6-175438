(* lin3xw8b_marg (lin3xw8b, 2026-12-25): THE REGISTER MARGIN THROUGH THE REFROZEN WORD AT ANY RESIDUE.
   vfrz2_mg, vfrz2_sk : value margin and shape of the residue-2 step (as lin3w58_marg.vfrzN_mg, vfrzN_sk): exit residue 2.
   frzB_k      : the refrozen word met at any residue c < 4;  tail_wordB : lin3xw8_marg.tail_wordR for vtlB, without a residue condition on an empty marker list.
   Mentions rOK and margin (register base without a level cap).  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e107_sweep lin3e131_foldw.
From L3 Require lin3e0_fastphi lin3e707_train lin3e111_int lin3e136_gap lin3e216_room lin3k_phi lin3c2_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv lin3e111_marg lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3v04_frozen lin3xs6_z_v04_frozen lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs6_z_w58_marg.
From L3 Require lin3xb8_zeron lin3xi3_marg lin3xs6_z_xi3_marg lin3xs6_rel lin3ya8_z_xs8_ladmarg lin3ya8_z_xb8_zeron.
From L3 Require Import lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold.
From L3 Require Import lin3xw2_marg lin3xw8_life lin3xw8_fold.
From L3 Require lin3xs6_z_w58_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow.
From L3 Require Import lin3w58_marg lin3xw8_marg lin3xw8b_two lin3xw8b_tail.
Local Open Scope nat_scope.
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
(* the refrozen word met at ANY residue c < 4: exit residue 2 for even c, 0 for odd c *)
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
   - destruct (lin3ya8_z_xs8_ladmarg.units_h r (p4 P) KE h w (i-1) q c a P R0 X eq_refl ltac:(lia) Q C eq_refl H) as (a1 & E1 & c1 & C1 & M1).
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
