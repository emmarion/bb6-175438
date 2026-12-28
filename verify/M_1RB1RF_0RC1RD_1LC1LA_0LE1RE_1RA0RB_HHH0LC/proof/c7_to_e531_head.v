(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 TM.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e28_to_e28_merge e35_to_e702_origin
 e37_to_e127_toti e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e38_win.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e20_zone lin3e22_climb
 lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz lin3e38_k2 lin3e15_ucls lin3e15_cross lin3e15_inst.
Lemma tail3_wNF u : lin3e12_inv2.tail3 (wNF u) = Some u.
Proof. unfold lin3e12_inv2.tail3, wNF. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma Wok2_word P h c u l1 s1 l2 s2 : (3 <= h)%nat -> (h <= P)%nat -> (c mod 4 = 3)%Z ->
  Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h) = Tv (wNF u) -> NF (wNF u) -> length (wNF u) = h ->
  okS (wIn u) = Some (l1, s1) -> okS (wOut u) = Some (l2, s2) -> N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 ->
  Wok2 P h c = true.
Proof.
  intros H1 H2 Hc HY Hn Hl E1 E2 Hs1 Hs2. unfold Wok2. cbv zeta. rewrite HY, <- Hl, (lowW_Tv _ Hn), tail3_wNF, E1, E2, Tv_mod4, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Lemma mwinF_word p k0 jw dm wx w4 : (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw + 2 <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  dm mod 4 = 0 -> dm <> 0 -> (p4 (S (S jw)) - dm) mod p4 (S (S jw)) = Tv wx ->
  NF wx -> length wx = S jw -> okb wx = true -> Tv wx + 4 * N.of_nat (S p) + 7 <= p4 (S (S jw)) ->
  Tv wx < p4 jw -> 4 * Tv wx = Tv w4 -> NF w4 -> length w4 = (jw + 1)%nat -> okb w4 = true ->
  mwin false p k0 jw dm = true.
Proof.
  intros H1 H2 H3 H4 Hd4 Hd0 Ex Nx Lx Ox Sx Hlt E4 N4 L4 O4. unfold mwin. cbv zeta. rewrite Ex.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  rewrite (proj2 (N.eqb_eq _ _) Hd4), (proj2 (N.eqb_neq _ _) Hd0).
  rewrite (crB4_word (S p) (S jw) wx Nx Lx Ox Sx).
  rewrite (N.div_small _ _ Hlt). rewrite E4, <- L4, (lowW_Tv w4 N4), O4. reflexivity.
Qed.
(** the window of the word D D w: the shifted word D w D has four times its value *)
Lemma mwin_shift P h wx w (z t:Z) : wx = pD :: pD :: w -> (2 <= h)%nat -> (3 * h + 2 <= P)%nat ->
  length wx = S h -> NF wx -> okb wx = true -> okb (pD :: w ++ [pD]) = true ->
  (4 * Z.of_nat (2 * P + 1) + 7 <= 4 ^ Z.of_nat h)%Z -> 0 < Tv wx -> (3 * (z + Z.of_N (Tv wx)) = 4 * (mZ h * t))%Z ->
  mwin false P h h (Z.to_N (z mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  intros -> H2 HP L Nx Ox O4 G T0 C. change (Tv (pD :: pD :: w)) with (Tv w) in *. cbn [length] in L.
  assert (E16 : p4 (S (S h)) = 16 * p4 h) by (rewrite !Nat2N.inj_succ, !N.pow_succ_r'; lia).
  assert (EZ : (4 ^ Z.of_nat h = Z.of_N (p4 h))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EM : (4 ^ Z.of_nat (S (S h)) = 4 * mZ h)%Z) by (unfold mZ; rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia; reflexivity).
  assert (E4 : (mZ h = 4 * Z.of_N (p4 h))%Z) by (rewrite mZ_4, EZ; reflexivity).
  pose proof (lin3s7_blk.Tv_bnd w) as U. replace (S (length w)) with h in U by lia.
  rewrite (mod3 (Z.of_nat (S (S h))) z (4 * mZ h - Z.of_N (Tv w)) (t - 3)) by (rewrite ?EM; lia).
  replace (Z.to_N (4 * mZ h - Z.of_N (Tv w))) with (16 * p4 h - Tv w) by lia.
  pose proof (N.div_mod (Tv w) 4 ltac:(lia)) as DM. rewrite Tv_mod4 in DM.
  assert (Nw : NF w) by (apply (NF_app [pD; pD] w); exact Nx).
  apply (mwinF_word P h h _ (pD :: pD :: w) (pD :: w ++ [pD])); try assumption; try rewrite E16;
    try change (Tv (pD :: pD :: w)) with (Tv w); try change (Tv (pD :: w ++ [pD])) with (Tv (w ++ [pD])); try (clear - H2 HP G EZ U T0; lia).
  - symmetry. apply (N.mod_unique _ _ (4 * p4 h - Tv w / 4)); lia.
  - replace (16 * p4 h - (16 * p4 h - Tv w)) with (Tv w) by lia. apply N.mod_small. lia.
  - rewrite Tv_app. change (p4 (length [pD])) with 4. change (Tv [pD]) with 0. lia.
  - constructor; [reflexivity|]. apply NF_app. split; [exact Nw|repeat constructor].
  - cbn [length]. rewrite length_app. cbn [length]. lia.
Qed.
Lemma same_nf u w :
 NF u -> okS w=okGS w -> okS (u++w)=okGS (u++w).
Proof.
 intros H E. induction H as [|x v F H IH];[exact E|].
 cbn [app okS okGS]. rewrite IH.
 destruct (okGS (v++w)) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
Lemma okGS_len w l s : okGS w = Some (l, s) -> l = LpN (length w).
Proof. intro H. exact (proj1 (proj2 (proj2 (okGS_ok w l s H)))). Qed.
Lemma okGS_repC t l s : okGS t = Some (l, s) -> forall m, exists s', okGS (rep pC t m) = Some (LpN (length (rep pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [rep]. rewrite Ht, (okGS_len t l s Ht). split; [reflexivity|lia].
  - cbn [rep okGS length]. rewrite E. cbn [okG1]. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma okGS_D v l s : okGS v = Some (l, s) -> okGS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
(* The next level inserts a C, between a fixed prefix and a fixed suffix.
   Each C adds slack. A leading D then pays for the rest of the register. *)
Definition covers (p:list ps) t :=
 match okGS t with Some (_,s) => N.of_nat (length p) <=? s | None => false end.
Lemma paid_prefix p t k :
 NF p -> covers p t=true -> exists l s, okGS (p ++ rep pC t k)=Some (l,s).
Proof.
 intros F B. unfold covers in B. destruct (okGS t) as [[l s]|] eqn:E;[|discriminate].
 apply N.leb_le in B. destruct (okGS_repC _ _ _ E k) as (s' & R & U).
 destruct (okGS_ext p F _ _ _ R ltac:(lia)) as (m & r & W & _). now exists m,r.
Qed.
Lemma paid_head p t k h :
 NF p -> covers p t=true -> (h<=S (length p + (k + length t)))%nat ->
 exists l s, okGS (pD :: p ++ rep pC t k)=Some (l,s) /\ p4 h<=s+1.
Proof.
 intros F B H. destruct (paid_prefix _ _ k F B) as (m & r & W).
 eexists _,_. split;[exact (okGS_D _ _ _ W)|].
 rewrite (okGS_len _ _ _ W),length_app,rep_len.
 rewrite <-N.add_assoc, <-pow4_Lp. apply N.le_trans with (4^N.of_nat (S (length p+(k+length t))));[|lia].
 apply N.pow_le_mono_r;lia.
Qed.
Lemma covered_merge p t k :
 NF p -> NF t -> covers p t=true -> okb (pD :: p ++ rep pC t k)=true.
Proof.
 intros F N B. destruct (paid_prefix _ _ k F B) as (m & r & W).
 refine (okS_okb _ _ _ (okS_D _ m r _)).
 assert (H:NF (p ++ rep pC t k)) by (apply NF_app;split;[exact F|apply rep_NF;[reflexivity|exact N]]).
 rewrite <-app_nil_r at 1. rewrite same_nf;[|exact H|reflexivity].
 rewrite app_nil_r. exact W.
Qed.
(* Both values are determined by one amount T. The words start with DD.
   Three times the landing value is T+3*uD. The merge value gives 4*T+60
   after the same scaling by three. *)
Definition pattern cl p t m a b d :=
 let u:=t ++ map unfz (uvi cl) in
 NF p /\ NF u /\ NF m /\ (length (uvi cl)<=length (uvo cl))%nat /\
 (length m=S (length u)) /\
 covers (pD::p) (t++uvi cl)=true /\ covers (pD::p) (t++uvo cl)=true /\
 covers (pD::p) m=true /\ covers p (m++[pD])=true /\
 a=p4 (length u)*(3*Tv p+4) /\ 3*Tv u=b+p4 (S (length u)) /\
 3*Tv m=d+p4 (S (length m)) /\ (4*Z.of_N b+60=Z.of_N d+12*uD cl)%Z /\ 0<d.
Local Open Scope Z_scope.
Definition accepts cl P h c test := forall u l s l' s',
 Z.to_N ((AP P + uD cl - (c - c mod 4)) mod mZ h)=Tv (u++map unfz (uvi cl)) ->
 NF (u++map unfz (uvi cl)) -> length (u++map unfz (uvi cl))=h ->
 okGS (u++uvi cl)=Some (l,s) -> okGS (u++uvo cl)=Some (l',s') ->
 (N.of_nat (P-h)<=s)%N -> (N.of_nat (P-h)<=s')%N -> test=true.

Lemma paired cl p t m a b d k P h c test :
 pattern cl p t m a b d -> RegSz P ->
 h=(2+length p+k+length (t ++ map unfz (uvi cl)))%nat ->
 (3*h+2<=P)%nat -> 8*Z.of_nat P+11<=4^Z.of_nat h ->
 c mod 4=3 -> accepts cl P h c test ->
 (exists q,3*(3*Z.of_nat P+9+c-uD cl)+Z.of_N a*Z.of_N (p4 k)+Z.of_N b=mZ h*q) ->
 test=true /\ mwin false P h h (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros (F & I & M & W & L & U & V & J & K & A & B & D & E & G) R H Size Space C Test (q & Q).
 set (u:=t ++ map unfz (uvi cl)) in *.
 assert (Low: (2<=h)%nat) by lia.
 assert (LE:length (pD::pD::p ++ rep pC u k)=h) by (cbn [length];rewrite length_app,rep_len;lia).
 assert (MF:NF (pD::pD::p ++ rep pC m k)).
 { repeat constructor. apply NF_app. split;[exact F|apply rep_NF;[reflexivity|exact M]]. }
 pose proof (word_Tv p pC u k a b 0 A ltac:(rewrite N.add_0_r;exact B)) as T.
 pose proof (word_Tv p pC m k (4*a) d 0 ltac:(rewrite L,pow4_S,A;cbn [tdg];ring)
            ltac:(rewrite N.add_0_r;exact D)) as TM.
 rewrite N.add_0_r in T,TM. split.
 - assert (L1:length u=(length t+length (uvi cl))%nat) by (unfold u;rewrite length_app,length_map;reflexivity).
   assert (F1:NF (pD::p)) by (constructor;[reflexivity|exact F]).
   destruct (paid_head _ _ k h F1 U ltac:(cbn [length];rewrite length_app;lia)) as (l & s & O & S1).
   destruct (paid_head _ _ k h F1 V ltac:(cbn [length];rewrite length_app;lia)) as (l' & s' & O' & S2).
   specialize (Test (pD::pD::p ++ rep pC t k) l s l' s').
   cbn [app] in Test. rewrite <-!app_assoc,!rep_app in Test. fold u in Test.
   assert (P4:4^Z.of_nat h=Z.of_N (p4 h)) by (rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
   apply Test;try assumption;try (clear - Space S1 S2 P4;lia).
   + pose proof (Tv_bnd (pD::pD::p ++ rep pC u k)) as Bound. rewrite LE in Bound.
     change (Tv (pD::pD::p ++ rep pC u k)) with (Tv (p ++ rep pC u k)) in *.
     rewrite C,(AP_R P R). symmetry. apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;apply mZ_pos).
     symmetry. apply (mod3 _ _ _ (6*4^Z.of_nat (P-h)-q));[lia| |].
     * pose proof (pow4_L P) as Pow.
       replace (Z.of_nat (S P)) with (Z.of_nat (S h)+Z.of_nat (P-h)) in Pow by lia.
       rewrite Z.pow_add_r in Pow by lia. fold (mZ h) in Pow |- *.
       rewrite (Z.mul_sub_distr_l (mZ h) _ q), (Z.mul_comm 6 (4^Z.of_nat (P-h))), Z.mul_assoc.
       apply (f_equal Z.of_N) in T. rewrite N2Z.inj_add,N2Z.inj_mul in T.
       clear - Q T Pow. lia.
     * apply N2Z.inj_le in Bound. rewrite N2Z.inj_add,N2Z.inj_pow,nat_N_Z in Bound.
       change (Z.of_N 4) with 4 in Bound. lia.
   + repeat constructor. apply NF_app. split;[exact F|apply rep_NF;[reflexivity|exact I]].
 - refine (mwin_shift P h _ (p ++ rep pC m k) _ q eq_refl Low Size _ MF _ _ _ _ _).
   + cbn [length]. rewrite length_app,rep_len. lia.
   + exact (covered_merge (pD::p) m k ltac:(constructor;[reflexivity|exact F]) M J).
   + rewrite <-app_assoc,rep_app. apply covered_merge;[exact F|apply NF_app;split;[exact M|repeat constructor]|exact K].
   + lia.
   + change (0<Tv (p ++ rep pC m k))%N. lia.
   + change (Tv (pD::pD::p ++ rep pC m k)) with (Tv (p ++ rep pC m k)).
     apply (f_equal Z.of_N) in TM. rewrite N2Z.inj_add,!N2Z.inj_mul in TM.
     change (Z.of_N 4) with 4 in TM. change (Z.of_N 3) with 3 in TM. clear - TM Q E. lia.
Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P2 := Pnx (PK ka).
Let k := (ka - 1)%nat.
Let HR2 : RegSz P2. Proof. exact (regP2 ka Hk). Qed.
Let v := p4 k.
Lemma u_v : 4 ^ Z.of_nat ka = 4 * Z.of_N v.
Proof.
  unfold v. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4. replace (Z.of_nat ka) with (Z.succ (Z.of_nat k)) by (unfold k; lia).
  rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma P2_u : 3 * Z.of_nat P2 = 184 * 4 ^ Z.of_nat ka - 40.
Proof. pose proof (P_u ka Hk) as E. unfold P2, Pnx. lia. Qed.
Lemma P2_ka : (4 * ka + 30 <= P2)%nat.
Proof. pose proof (P_ka ka Hk). unfold P2, Pnx. lia. Qed.
Lemma c2z3 : 3 * c2z ka = - 1192 * 4 ^ Z.of_nat ka - 23.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c2z. lia. Qed.
Lemma c2K_m4 : c2K ka mod 4 = 3.
Proof.
  unfold c2K. rewrite mod_mZ_4. pose proof c2z3 as E.
  assert (E4 : exists w, c2z ka = 3 + w * 4).
  { exists ((c2z ka - 3) / 4).
    lia. }
  destruct E4 as [w Ew]. rewrite Ew. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma paired2 :
 Wok2 P2 (ka+5) (c2K ka)=true /\
 mwin false P2 (ka+5) (ka+5) (Z.to_N ((12*Z.of_nat P2+16+4*c2K ka) mod 4^Z.of_nat (S (S (ka+5)))))=true.
Proof.
 pose proof P2_ka as S2. pose proof P2_u as E.
 refine (paired ucfz [lin3k_phi.pA] [] [pB;pD;pD;pC] 2560 128 524 k P2 (ka+5) (c2K ka) _ _
                HR2 _ _ _ c2K_m4 _ _).
 - repeat split;repeat constructor.
 - change (ka+5=2+1+k+3)%nat. unfold k. lia.
 - lia.
 - rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 5) with 1024. lia.
 - intros u l s l' s' T F L I O B D.
   refine (Wok2_word P2 (ka+5) (c2K ka) u l s l' s' ltac:(lia) ltac:(lia) c2K_m4 T F L _ _ B D).
   apply NF_app in F. unfold wIn. rewrite same_nf;[exact I|exact (proj1 F)|reflexivity].
   apply NF_app in F. unfold wOut. rewrite same_nf;[exact O|exact (proj1 F)|reflexivity].
 - exists (-3*(c2z ka/mZ (ka+5))).
   change (uD ucfz) with 4. change (Z.of_N 2560) with 2560. change (Z.of_N 128) with 128.
   pose proof c2z3. pose proof u_v. unfold c2K. rewrite Z.mod_eq by (pose proof (mZ_pos (ka+5));lia).
   rewrite Z.mul_assoc,(Z.mul_comm (mZ (ka+5)) (-3)),<-Z.mul_assoc. lia.
Qed.
Theorem wok2_K : Wok2 P2 (ka + 5) (c2K ka) = true.
Proof. exact (proj1 paired2). Qed.
Theorem mwin2_K : mwin false P2 (ka + 5) (ka + 5) (Z.to_N ((12 * Z.of_nat P2 + 16 + 4 * c2K ka) mod 4 ^ Z.of_nat (S (S (ka + 5))))) = true.
Proof. exact (proj2 paired2). Qed.
End K.
Local Open Scope nat_scope.
Theorem wok2_generic P h c :
 Wok2 P h c=true -> WokG (AP P) ucfz P h c=true.
Proof.
 unfold Wok2,WokG. cbv zeta.
 change (uD ucfz) with 4%Z. change (Z.of_N (ub ucfz)) with 3%Z.
 set (om:=lowW (Z.to_N ((AP P+4-(c-c mod 4)) mod mZ h)) h).
 intro H. apply andb_prop in H as [H T].
 destruct (lin3e12_inv2.tail3 om) as [u|] eqn:E;[|discriminate].
 pose proof (lin3e12_inv2.tail3_ok _ _ E) as Y.
 assert (L:length om=h) by (unfold om;apply lowW_length).
 assert (F:NF u).
 { assert (A:NF om) by (unfold om;apply NF_lowW).
   rewrite Y in A. apply NF_app in A. exact (proj1 A). }
 assert (A:(h-length (uvi ucfz))=length u).
 { rewrite Y in L. unfold wNF in L. rewrite length_app in L.
   change (length (uvi ucfz)) with 3. cbn [length] in L. lia. }
 rewrite Y,A. unfold wNF. rewrite firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
 cbn [firstn skipn app]. rewrite app_nil_r.
 rewrite <- (same_nf u (uvi ucfz) F eq_refl), <- (same_nf u (uvo ucfz) F eq_refl).
 change (u++uvi ucfz) with (wIn u). change (u++uvo ucfz) with (wOut u).
 rewrite T. apply andb_prop in H as [H Z0]. apply andb_prop in H as [H C].
 apply andb_prop in H as [_ J]. rewrite J,C,Z0. reflexivity.
Qed.
End lin3e38_win.

Module lin3e503_back.
Import lin3r20_jumpc lin3s7_blk Znumtheory.
Local Open Scope N_scope.
Lemma ok_complete w : okW w -> exists l s, okS w=Some (l,s).
Proof.
 induction w as [|x w IH].
 - intro. eexists. eexists. reflexivity.
 - intros (H & V). destruct (IH H) as (l & s & E).
   pose proof (okS_ok _ _ _ E) as (_ & B & C).
   cbn [okS]. rewrite E. destruct x;try (eexists; eexists;reflexivity);
     try (subst w;eexists;eexists;reflexivity).
   rewrite (proj2 (N.leb_le 1 s) ltac:(lia)). eexists. eexists. reflexivity.
Qed.
End lin3e503_back.

Module lin3e503_base.
Import lin3e38_win lin3e503_back lin3k_phi lin3r20_jumpc lin3s7_blk Znumtheory lin3e15_cross.
Local Open Scope N_scope.
Definition more (o p:option (N*N)) :=
 match o,p with
 | None,_ => True
 | Some (l,v),Some (m,w) => l<=m /\ v<=w
 | _,_ => False
 end.
Lemma more_part d o p : more o p -> more (okG1 (pairOf d) o) (okG1 (pairOf d) p).
Proof.
 destruct o as [[l v]|],p as [[m w]|];cbn [okG1 more];try tauto.
 intros (A & B). unfold pairOf. repeat destruct (_ =? _);cbn [more];try (split;lia).
 destruct (N.leb_spec 1 v), (N.leb_spec 1 w);cbn [more];auto;lia.
Qed.
Lemma more_nf u v w : NF u -> more (okGS v) (okGS w) ->
 more (okGS (u++v)) (okGS (u++w)).
Proof.
 intros F M. induction F as [|x u X U IH];[exact M|].
 specialize (more_part (tdg x) _ _ IH) as H.
 rewrite (pairOf_tdg _ X) in H. exact H.
Qed.
Lemma improve u v w :
 okS v=okGS v -> okS w=okGS w ->
 more (okGS v) (okGS w) -> NF u -> okW (u++v) -> okW (u++w).
Proof.
 intros V W M F O. destruct (ok_complete _ O) as (l & s & E).
 pose proof (more_nf _ _ _ F M) as H.
 rewrite <-(same_nf _ _ F V),<-(same_nf _ _ F W),E in H.
 destruct (okS (u++w)) as [[m t]|] eqn:B;[exact (proj1 (okS_ok _ _ _ B))|contradiction].
Qed.
End lin3e503_base.

Module lin3c7_cross.
Import lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3s14_ltape.
Fixpoint lowN (l : list N) (h : nat) : list ps := match h with O => [] | S h' => pairOf (nth h' l 0) :: lowN l h' end.
Fixpoint lowL (l : list N) (h : nat) (acc : list ps) {struct h} : list ps :=
  match h with
  | O => acc
  | S h' => match l with [] => lowL [] h' (pD :: acc) | d :: l' => lowL l' h' (pairOf d :: acc) end
  end.
Definition lowWL (T : N) (h : nat) : list ps := lowL (tl (lin3e0_fastphi.digN T)) h [].
Lemma lowN_nil h : lowN [] h = repeat pD h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowN repeat]. rewrite IH. destruct h; reflexivity. Qed.
Lemma repeat_snoc {A} (a : A) h : repeat a h ++ [a] = a :: repeat a h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [repeat app]. rewrite IH. reflexivity. Qed.
Lemma lowN_cons d l h : lowN (d :: l) (S h) = lowN l h ++ [pairOf d].
Proof. induction h as [|h IH]; [reflexivity|]. change (lowN (d :: l) (S (S h))) with (pairOf (nth h l 0) :: lowN (d :: l) (S h)). rewrite IH. reflexivity. Qed.
Lemma lowL_spec h : forall l acc, lowL l h acc = lowN l h ++ acc.
Proof.
  induction h as [|h IH]; intros l acc; [reflexivity|]. destruct l as [|d l]; cbn [lowL].
  - rewrite IH, !lowN_nil. change (repeat pD (S h)) with (pD :: repeat pD h). rewrite <- repeat_snoc, <- app_assoc. reflexivity.
  - rewrite IH, lowN_cons, <- app_assoc. reflexivity.
Qed.
Lemma lowW_lowN T h : lowW T h = lowN (tl (lin3e0_fastphi.digN T)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec T) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW lowN]. rewrite IH. f_equal. f_equal.
  rewrite <- Hv at 1. rewrite lin3s11_train.val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN T); destruct h; reflexivity.
Qed.
Lemma lowWL_eq T h : lowWL T h = lowW T h.
Proof. unfold lowWL. rewrite lowL_spec, app_nil_r, lowW_lowN. reflexivity. Qed.
End lin3c7_cross.

Module lin3e512_head.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_back lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
Lemma carry_round a h : (4<=h)%nat -> a mod 1024=256 ->
 rndK 3 (lowW (a-4) h)=Some (lowW (a-12) h,8%nat).
Proof.
 intros H R. pose proof (N.div_mod a 1024 ltac:(lia)) as D. rewrite R in D.
 assert (A:(a-4) mod 1024=252) by (symmetry;apply (N.mod_unique _ _ (a/1024));lia).
 assert (B:(a-12) mod 1024=244) by (symmetry;apply (N.mod_unique _ _ (a/1024));lia).
 assert (C:(a-4)/256=(a-12)/256).
 { transitivity (4*(a/1024));[symmetry;apply (N.div_unique _ _ _ 252)|apply (N.div_unique _ _ _ 244)];(first [clear - A B D R; (clear - R;lia) | clear; lia | lia]). }
 replace h with (h-4+4)%nat by (clear - H;lia). rewrite !lowW_app,(lowW_mod (a-4) 4),(lowW_mod (a-12) 4).
 change (4^N.of_nat 5) with 1024. change (4^N.of_nat 4) with 256. rewrite A,B,C.
 apply rndK_app;[apply NF_lowW|reflexivity].
Qed.
Lemma carry_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 1024=256 -> okW (lowW (a-12) h) -> a+c+7<=M -> 8<=c ->
 head1B 3 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y+1) (S h)) with (pairOf (((y+1)/4^N.of_nat (S h)) mod 4)::lowW (y+1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y+1) h). assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y+1).
 { pose proof (Tv_lowW (y+1) h) as D. rewrite R,N.add_0_r,N.mod_small in D by (clear - B;lia). exact D. }
 set (w:=rpf f0 1 v).
 assert (G:NF w).
 { unfold w. rewrite rpf_split. apply NF_app. split;[apply NF_rpu|].
   constructor;[destruct (lastb 1 v);reflexivity|constructor]. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U. fold w in U. rewrite L,T in U.
 change (2*N.of_nat 1+2) with 4 in U.
 assert (W:Tv w=a-4) by (unfold a;lia).
 assert (I:lowW (a-4) (S h)=w).
 { pose proof (lowW_Tv w G) as P. unfold w at 2 in P. rewrite rpf_length,L,W in P. exact P. }
 pose proof (carry_round a (S h) H A) as Q. rewrite I in Q.
 set (b:=lowW (a-12) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-12) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 assert (D:12<=a) by (pose proof (N.div_mod a 1024 ltac:((clear; lia)));(clear - A;lia)).
 assert (P:Tv b=a-12).
 { pose proof (Tv_lowW (a-12) (S h)) as X.
   assert (R4:(a-12) mod 4=0).
   { pose proof (N.div_mod a 1024 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (256*(a/1024)+61));(first [clear - A B D E H H0 J M R U V W a b w; (first [clear - A;lia | clear - A B D E M R; lia | lia]) | clear; lia | lia]). }
   rewrite R4,N.add_0_r,N.mod_small in X by (fold M;(clear - A D E M a; lia)). exact X. }
 destruct (ok_complete _ O) as (l & s & X).
 unfold head1B. change (plo pD) with 1%nat. fold w. rewrite Q.
 destruct b as [|b r];[discriminate|]. rewrite (okS_okb _ _ _ X),Y,P,W,L.
 cbn [length] in Z. replace (length r) with h by lia. fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. change (N.of_nat 8) with 8. repeat split;try apply Nat.eqb_refl;(first [clear - A B D E H J M U V W a w; lia | clear - J; lia | lia]).
Qed.
End lin3e512_head.

Module lin3e531_head.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
Lemma fresh_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 -> okW (lowW (a-4) h) -> a+c+7<=M -> 8<=c ->
 head1B 0 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y+1) (S h)) with (pairOf (((y+1)/4^N.of_nat (S h)) mod 4)::lowW (y+1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y+1) h). assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y+1).
 { pose proof (Tv_lowW (y+1) h) as D. rewrite R,N.add_0_r,N.mod_small in D by (clear - B;lia). exact D. }
 set (w:=rpf f0 1 v).
 assert (G:NF w).
 { unfold w. rewrite rpf_split. apply NF_app. split;[apply NF_rpu|].
   constructor;[destruct (lastb 1 v);reflexivity|constructor]. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U. fold w in U. rewrite L,T in U.
 change (2*N.of_nat 1+2) with 4 in U.
 assert (W:Tv w=a-4) by (unfold a;lia).
 assert (I:lowW (a-4) (S h)=w).
 { pose proof (lowW_Tv w G) as P. unfold w at 2 in P. rewrite rpf_length,L,W in P. exact P. }
 assert (Q:rndK 0 w=Some (lowW (a-4) (S h),0%nat)) by (rewrite I;reflexivity).
 set (b:=lowW (a-4) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-4) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 assert (P:Tv b=a-4) by (rewrite I;exact W).
 destruct (ok_complete _ O) as (l & s & X).
 unfold head1B. change (plo pD) with 1%nat. fold w. rewrite Q.
 destruct b as [|b r];[discriminate|]. rewrite (okS_okb _ _ _ X),Y,P,W,L.
 cbn [length] in Z. replace (length r) with h by (clear - A B E H J M U V W Z a w;lia). fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. change (N.of_nat 0) with 0. repeat split;try apply Nat.eqb_refl;(clear - E H J M U V W a w;lia).
Qed.
End lin3e531_head.
