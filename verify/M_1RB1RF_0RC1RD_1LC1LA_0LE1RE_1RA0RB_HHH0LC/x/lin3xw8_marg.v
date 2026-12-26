(* lin3xw8_marg (lin3xw8, 2026-12-25): THE REGISTER MARGIN THROUGH THE KE LADDER FOR ANY ODD e.  lin3xw2_marg with the inner residue a parameter.
   kw_res      : the marker 3e + 20 has residue 3 e mod 4 (1 or 3); the rest R behind the refrozen word has residue 0, for both.
   first_kR, refrozen_kR, frzA_kR, tail_wordR : the steps of lin3xw2_marg with a first blank / marker of residue 3 allowed; the frozen word met at residue 3
                 is lin3w58_marg.vfrzN_mg (it already treats 1 and 3); its exit residue is 0 for both.
   kw_word     : lin3xw2_marg.ke_word for every rung w <= p and odd e: exit KV, digit x, q + 2p + 7 pairs, the same as for e = 3 mod 4.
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
Lemma kw_res p w g1 : kwB p w g1=true -> (rN (keX p w g1)=1 \/ rN (keX p w g1)=3) /\ rN (keR p w g1)=0.
Proof.
 intro H. destruct (kwB_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (kwY_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(keE p w g1 mod 2=1)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,keX,keR. generalize dependent (keE p w g1). intros e. intros.
 pose proof (N.div_mod e 2 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/2)%N) in *. clearbody d.
 pose proof (N.div_mod d 2 ltac:(lia)) as D2. pose proof (N.mod_lt d 2 ltac:(lia)) as D3.
 set (d0:=(d mod 2)%N) in *. set (d1:=(d/2)%N) in *. clearbody d0 d1. subst e. subst d. split.
 - assert (Dd:d0=0%N \/ d0=1%N) by lia. destruct Dd as [->| ->];[right|left].
   + replace (3*(2*(2*d1+0)+1)+20)%N with (3+(3*d1+5)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
   + replace (3*(2*(2*d1+1)+1)+20)%N with (1+(3*d1+7)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
 - assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*(2*(2*d1+d0)+1)-20=k*4)%N).
   { assert (Dd:d0=0%N \/ d0=1%N) by lia. destruct Dd as [->| ->];[exists (6*N.of_nat a-2*LpN w-2*d1-4)%N|exists (6*N.of_nat a-2*LpN w-2*d1-5)%N];lia. }
   destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Lemma first_kR r X x q s X0 : x<=1 ->
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z -> rN X0=1 \/ rN X0=2 \/ rN X0=3 -> margin r X KE x q 0 s ->
 exists a,vfst s X0=Some a /\ margin r X KE (1-x) (q+x) (rN X0) a.
Proof.
 intros Hx R0 A Q L U M4 F. destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 assert (Im:exists e,I=(4*e)%Z).
 { unfold bres in B0. exists (-((-I)/4))%Z. pose proof (Z.div_mod (-I) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (-I) 4 ltac:(lia)). lia. }
 assert (Pm:exists e,p4 q=(4*e)%Z) by (exists (p4 (q-1));rewrite <-p4S';f_equal;lia).

 destruct Hd as [|hd [|hd2 Hd]];cbn [length] in Len;[| |lia].
 - assert (X01:x=0) by lia. subst x.
   destruct (nil_mg q I X0 m ltac:(lia) M B L B0) as (a & E & HM & HT). exists a. split;[exact E|]. split.
   + destruct Im as (i & Im). destruct Pm as (e & Pm). clear - E Im Pm M4. unfold vfst in E.
     destruct (Nat.eqb (bres I) 0);[|discriminate]. cbv zeta in E. unfold fits,bokP.
     lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];(split;[reflexivity|]);(split;[reflexivity|]);(split;[lia|]);left;
      (split;[lia|]);apply bres_sub;exists (-2*i-1+4*e)%Z;lia.
   + eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
 - assert (X01:x=1) by lia. subst x.
   destruct (lin3xi3_marg.low_mg hd q I 0 X0 m ltac:(lia) M B L B0) as (a & E & HM & HT). exists a. split;[exact E|]. split.
   + destruct Im as (i & Im). destruct Pm as (e & Pm). clear - E Im Pm M4. Local Transparent lin3xi3_cell.vlow. unfold lin3xi3_cell.vlow in E. Local Opaque lin3xi3_cell.vlow.
     destruct (Nat.eqb (bres I) 0);[|discriminate]. unfold fits,bokP.
     lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];(split;[reflexivity|]);(split;[reflexivity|]);(split;[lia|]);left;
      (split;[lia|]);apply bres_sub;exists (-2*i-1+8*e)%Z;lia.
   + eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma refrozen_kR r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 nchk p g=true -> c=1 \/ c=3 -> margin r X KE h q c s ->
 exists a,vfrzN s p g=Some a /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B1:bres I=1 \/ bres I=3) by (unfold bokP in R;lia).
 destruct (vfrzN_mg Hd q I p g m ltac:(lia) M B L G ltac:(destruct B1 as [B1|B1];rewrite B1;reflexivity)) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. split;[exact E|]. split.
 - pose proof (vfrzN_sk Hd q I p g a ltac:(lia) E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frzA_kR r X h q p s g c : h<=1 -> 1<=p -> (c=0 \/ c=1 \/ c=3) ->
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z -> (bnE p<=g)%N ->
 margin r X KE h q c s ->
 exists a,vfrzA s p g=Some a /\ margin r X KE (1-h) (q+h) (if Nat.eqb c 0 then 2 else 0) a.
Proof.
 intros H1 P1 C R0 A Q L U G F. pose proof F as (F1 & _). destruct s as [[[j Hd] v] I]. destruct F1 as (_ & Len & _ & RB).
 destruct C as [->|[->| ->]];cbn [Nat.eqb].
 - assert (B0:Nat.eqb (bres I) 0=true) by (apply Nat.eqb_eq;unfold bokP in RB;lia).
   destruct h as [|[|h]];[| |lia].
   + destruct (lin3ya8_z_xb8_zeron.zeroN_e r X q p _ g R0 A Q L U P1 G F) as (a & E & M). exists a.
     destruct Hd as [|hd Hd];[|discriminate Len]. unfold vfrzA. rewrite B0,Nat.add_0_r. exact (conj E M).
   + destruct (zero_e r X q p _ g R0 A Q L U P1 G F) as (a & E & M). exists a.
     destruct Hd as [|hd Hd];[discriminate Len|]. unfold vfrzA. rewrite B0,Nat.add_1_r. exact (conj E M).
 - assert (B0:Nat.eqb (bres I) 0=false) by (apply Nat.eqb_neq;unfold bokP in RB;lia).
   assert (NC:nchk p g=true) by (unfold nchk;apply andb_true_iff;split;[apply Nat.leb_le;lia|apply N.leb_le;exact G]).
   destruct (refrozen_kR r X h q p _ g 1 R0 A Q L U NC (or_introl eq_refl) F) as (a & E & M). exists a. unfold vfrzA. rewrite B0. split;[exact E|].
   destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
 - assert (B0:Nat.eqb (bres I) 0=false) by (apply Nat.eqb_neq;unfold bokP in RB;lia).
   assert (NC:nchk p g=true) by (unfold nchk;apply andb_true_iff;split;[apply Nat.leb_le;lia|apply N.leb_le;exact G]).
   destruct (refrozen_kR r X h q p _ g 3 R0 A Q L U NC (or_intror eq_refl) F) as (a & E & M). exists a. unfold vfrzA. rewrite B0. split;[exact E|].
   destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
Qed.
(* the shared tail: from the register behind the first blank to the end of the older word *)
Theorem tail_wordR r P w h q c a ms X0 i R Pw g : (ms=[] /\ (c=0 \/ c=1 \/ c=3) /\ i=0) \/ (ms=hsL w (i-1)++[X0] /\ 1<=i /\ (c=1 \/ c=2) /\ (rN X0=1 \/ rN X0=3) /\ w+i<=P) ->
 h<=1 -> rOK r -> 128<=P -> 1<=w<=P -> 1<=Pw<=P -> 64<=q -> q+i+w+Pw+3<=limit P ->
 (Z.of_N X0<=64*p4 P)%Z -> (BQ (q+i)<=Z.of_N (6*LpN w))%Z -> (Z.of_N (6*LpN w)+40<=32*p4 P)%Z ->
 (BQ (q+i+h+w)<=Z.of_N R<=64*p4 P)%Z -> rN R=0 -> (BQ (q+i+h+w+2+Pw)<=Z.of_N g<=64*p4 P)%Z ->
 margin r (p4 P) KE h q c a ->
 exists t,vtl a ms w (bnE w+R) Pw g=Some t /\ margin r (p4 P) KV (1-h) (q+i+h+w+Pw+5) (rN g) t.
Proof.
 intros MS H1 R0 L W PW Q U SX B1 S2 B3 R4 B5 H. pose proof (big_price _ L) as X.
 assert (T:exists b c0,(c0=0 \/ c0=1 \/ c0=3) /\ vtrain a ms=Some b /\ margin r (p4 P) KE h (q+i) c0 b).
 { destruct MS as [(-> & C & ->)|(-> & I1 & C & RX & WI)].
   - exists a,c. rewrite Nat.add_0_r. split;[exact C|]. split;[apply train_nil|exact H].
   - destruct (lin3ya8_z_xs8_ladmarg.units_h r (p4 P) KE h w (i-1) q c a P R0 X eq_refl ltac:(lia) Q C eq_refl H) as (a1 & E1 & c1 & C1 & M1).
     destruct (marker_r r (p4 P) KE h (q+(i-1)) c1 a1 X0 R0 X ltac:(lia) ltac:(discriminate) M1 ltac:(destruct C1 as [->| ->];exact (N2Z.is_nonneg _)) SX) as (b & E2 & M2).
     exists b,(rN X0). split;[destruct RX as [-> | ->];[right;left|right;right];reflexivity|]. split.
     + rewrite (train_snoc _ _ _ _ E1). exact E2.
     + replace (q+i) with (S (q+(i-1))) by lia. exact M2. }
 destruct T as (b & c0 & C0 & Eb & Mb).
 destruct (frzA_kR r _ h (q+i) w b (bnE w+R)%N c0 H1 ltac:(lia) C0 R0 X ltac:(lia) B1 S2 ltac:(lia) Mb) as (e & Ee & He).
 assert (Un:exists d,vtrain e (dtsN w)=Some d /\ margin r (p4 P) KE (1-h) (q+i+h+w) 2 d).
 { destruct C0 as [->|[->| ->]];cbn [Nat.eqb] in He.
   - exact (units_two r P (1-h) (q+i+h) e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) He).
   - exact (units_from r P (1-h) (q+i+h) 0 e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He).
   - exact (units_from r P (1-h) (q+i+h) 0 e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He). }
 destruct Un as (d & Ed & Hd).
 destruct (end_false r _ (1-h) (q+i+h+w) d R R0 X ltac:(lia) B3 Hd) as (u & Eu & Hu). rewrite R4 in Hu.
 destruct (units_k r P (1-h) (q+i+h+w+2) u Pw R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (1-h) (q+i+h+w+2+Pw) v g R0 X ltac:(lia) B5 Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vtl. rewrite Eb,Ee,Ed. replace (bnE w+R-bnE w)%N with R by lia. rewrite Eu,Ev. exact Et.
 - replace (q+i+h+w+Pw+5) with (q+i+h+w+2+Pw+3) by lia. exact Ht.
Qed.
Theorem kw_word r P p w x q s g1 g2 : x<=1 ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> kwB p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (keZ p w g1))%Z -> (BQ (q+x+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+1+p)<=Z.of_N (keR p w g1))%Z ->
 (BQ (q+2*p+4)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 margin r (p4 P) KE x q 0 s ->
 exists a,vkw s p w g1 g2=Some a /\ margin r (p4 P) KV x (q+2*p+7) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx R0 L J Q U CB CG BZ Bx BR Bg H. pose proof (big_price _ L) as X.
 destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (kw_res p w g1 CB) as (RX & RR). destruct (kwY_eq p w g1 CB) as (PY & _).
 assert (SZ:(Z.of_N (keZ p w g1)+40<=32*p4 P /\ Z.of_N (keX p w g1)<=64*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\ Z.of_N (keR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (lin3k_phi.Lp p)+1)%Z) by (replace (p+1) with (S p) by lia;apply lin3e136_gap.p4_Lp).
   assert (L3:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   destruct (deep_L w (p-w)) as (l3 & Lw1 & Lw2). replace (w+(p-w)) with p in Lw1 by lia.
   pose proof (LpN_eq p). pose proof (LpN_eq (p+1)). pose proof (LpN_eq w). pose proof (lin3c2_phi.Lp_ge5 p ltac:(lia)).
   unfold keZ. destruct (Nat.eqb w p);unfold keX,keR in *;lia. }
 destruct SZ as (S1 & S2 & S3 & S4).
 assert (RZ:rN (keZ p w g1)=if Nat.eqb w p then rN (keX p w g1) else 2).
 { unfold keZ. destruct (Nat.eqb w p);[reflexivity|]. unfold rN. pose proof (LpN_m4 p) as LM. rewrite N.Div0.mul_mod,LM. reflexivity. }
 destruct (first_kR r _ x q s (keZ p w g1) Hx R0 X ltac:(lia) BZ S1 ltac:(rewrite RZ;destruct (Nat.eqb w p);[destruct RX as [-> | ->];[left|right;right];reflexivity|right;left;reflexivity]) H) as (a & Ea & Ma).
 destruct (tail_wordR r P w (1-x) (q+x) (rN (keZ p w g1)) a (keM p w g1) (keX p w g1) (p-w) (keR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try lia.
 - unfold keM. rewrite RZ. destruct (Nat.eqb w p) eqn:E;[left;apply Nat.eqb_eq in E;split;[reflexivity|split;[destruct RX as [-> | ->];[right;left|right;right];reflexivity|lia]]|right;apply Nat.eqb_neq in E].
   replace (p-w-1) with (p-1-w) by lia. repeat split;try lia;exact RX.
 - replace (q+x+(p-w)+(1-x)+w) with (q+1+p) by lia. split;[exact BR|exact S4].
 - replace (q+x+(p-w)+(1-x)+w+2+(p+1)) with (q+2*p+4) by lia. exact Bg.
 - exists t. split.
   + unfold vkw. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (1-(1-x)) with x in Mt by lia. replace (q+x+(p-w)+(1-x)+w+(p+1)+5) with (q+2*p+7) in Mt by lia. exact Mt.
Qed.
