From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3d25_train lin3e105_skel lin3e107_cfold lin3e111_conv lin3e111_marg lin3e17_val lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e683_rank lin3e714_reserve lin3e714_train lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_floor lin3e758_ice lin3e758_width lin3e82_word lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f14_frozen lin3i03_meter lin3k_phi lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From L3 Require Import lin3e82_word lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From Coq Require Import Bool.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e51_wake lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Definition mf0Z (z:Z) : Z := (2*(2*z+1)*z)%Z.
Lemma mf0_Z q : mf0Z (Z.of_nat q)=Z.of_nat (mf0 q). Proof. unfold mf0Z,mf0. lia. Qed.
Definition bnE (p:nat) : N := N.of_nat (Nfz p).
Definition vfrz0 (s:sst) (p:nat) (g2:N) : option sst :=
 match s with
 | (KE,[hd],q,Iv) =>
   if andb (andb (Nat.leb 1 p) (N.leb (bnE p) g2)) (Nat.eqb (bres Iv) 0) then
    (if andb (andb (andb (Z.leb (Z.of_nat hd) 1) (Z.leb 0 (lval [hd] q Iv)))
         (Z.leb (2*lval [hd] q Iv+4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+16) (8*p4 q*(Z.of_nat hd+1))))
         (Z.leb (4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+12) (Z.of_N (6*LpN p)))
     then Some (KE,[],S q,(-2*Iv-4+8*p4 q-Z.of_N (6*LpN p))%Z) else None)
   else None
 | _ => None
 end.
Theorem vfrz0_ok s p g2 s1 : vfrz0 s p g2=Some s1 -> forall W G,Rep s W G -> forall l n r,exists W' G' n',Rep s1 W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
 cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (List.map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2-bnE p)) *> r)) /\
 n'+clS s1 W'+N.to_nat G'+length (fbL p (N.to_nat (g2-bnE p)))=n+clS s W+N.to_nat G+length (fzBL p (N.to_nat g2)).
Proof.
 destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
 unfold vfrz0 in HV. destruct k;try discriminate HV.
 destruct Hd as [|hd [|hd2 Hd]];try discriminate HV.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g2)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [C0 CO]. apply andb_true_iff in C0 as [Hp Hg].
 apply Nat.leb_le in Hp. apply N.leb_le in Hg. apply Nat.eqb_eq in CO.
 match type of HV with (if ?c then _ else _)=_ => destruct c eqn:C;[|discriminate] end.
 bools. apply Some_inj in HV. cbn [cfgS clS kT isV] in *.
 pose proof (frz_room0 p) as HN.
 assert (Eg:N.to_nat g2=Nfz p+N.to_nat (g2-bnE p)) by (unfold bnE in *;lia).
 assert (ER:Z.of_N (6*LpN p)=Z.of_nat (6*Lp p)) by (rewrite LpN_eq;lia).
 rewrite lin3e93_sweep.dts_dtsN,Eg.
 change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2-bnE p)) *> ?r)) with (fbehind p (N.to_nat (g2-bnE p)) r).
 set (g:=N.to_nat (g2-bnE p)) in *.
 rewrite mf0_Z in *.
 destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
 destruct (frozen_tE_g0_law_hd p Hp (Nfz p) g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX;lia) ltac:(rewrite LX;lia))
   as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
 rewrite LX in *.
 assert (ES:s1=(KE,[],S q,-2*Iv-4+8*4^Z.of_nat q-Z.of_nat (6*Lp p))%Z) by (subst s1;repeat f_equal;lia).
 rewrite ES.
 apply (fin_stepC KE [hd] Iv W G KE [] (S q) (-2*Iv-4+8*4^Z.of_nat q)%Z (6*Lp p) (4*(mf0 q+1)+12*q+12) X
          (fun r=>fzB p ([S0]^^(Nfz p+g) *> r)) (fun r=>fbehind p g r) _ _ (fun r=>fzB_L p (Nfz p+g) r) (fun r=>fbehind_L p g r)).
 - intros l n r. rewrite CO. apply R.
 - lia.
 - exists Z,kk,c. split;[intro E0;subst Z;cbn [length] in A3;lia|]. split;[lia|]. split;[reflexivity|].
   split;[lia|]. split;[lia|]. rewrite CO. intros l0 n0 r0. cbv beta. apply progress_evstep. apply RL.
Qed.
Local Transparent BQ.
Lemma mf0_bound q : (0<=mf0Z (Z.of_nat q) /\ 4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+16<=BQ q)%Z.
Proof.
 unfold BQ. cbv zeta. polys q. unfold mf0Z,mfZ in *. split;nia.
Qed.
Lemma frz0_mg hd q Iv p g2 m :
 2<=q -> Mg (KE,[hd],q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N (6*LpN p))%Z ->
 1<=p -> (bnE p<=g2)%N -> bres Iv=0 ->
 exists s',vfrz0 (KE,[hd],q,Iv) p g2=Some s' /\
  (Mg s' (2*m-Z.of_N (6*LpN p)-40) /\ 2*zl s'=4*zl (KE,[hd],q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh Hp Hg CO.
 destruct (mf0_bound q) as (V1 & V2).
 pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP.
 unfold vfrz0. replace (Nat.leb 1 p) with true by (symmetry;apply Nat.leb_le;exact Hp).
 replace (N.leb (bnE p) g2) with true by (symmetry;apply N.leb_le;exact Hg).
 rewrite CO. cbn [andb Nat.eqb]. unfold lval. rewrite CO.
 generalize dependent (Z.of_N (6*LpN p)). intros room Hh.
 generalize dependent (mf0Z (Z.of_nat q)). intros v V1 V2.
 generalize dependent (BQ q). intros bq Hm Hh V2.
 cbn [Mg] in HM. destruct HM as [Hhd HM]. cbn [hv].
 destruct hd as [|[|hd]];[| |lia];fin_mg2.
Qed.
Local Opaque BQ.
Lemma frz0_sk hd q Iv p g2 s' : vfrz0 (KE,[hd],q,Iv) p g2=Some s' -> fits s' (KE,0,S q,2).
Proof.
 intro HV. unfold vfrz0 in HV. pose proof (LpN_m4 p) as LM. pose proof (p4S' q) as PS.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g2)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
 ifs HV. apply Some_inj in HV. subst s'. unfold fits,bokP. cbn [length].
 (split;[reflexivity|]);(split;[reflexivity|]);(split;[reflexivity|]). left. split;[lia|].
 assert (Q:exists e,p4 q=(4*e)%Z \/ q=0).
 { destruct q as [|q'];[exists 0%Z;right;reflexivity|exists (p4 q');left;apply p4S']. }
 unfold bres in *. destruct Q as (e & [Q|Q]).
 - rewrite Q. generalize dependent (LpN p). intros. lia.
 - subst q. change (p4 0) with 1%Z. generalize dependent (LpN p). intros. lia.
Qed.
Lemma zero_e r X q p s g :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 1<=p -> (bnE p<=g)%N -> margin r X KE 1 q 0 s ->
 exists a,vfrz0 s p g=Some a /\ margin r X KE 0 (S q) 2 a.
Proof.
 intros R0 A Q L U P1 G F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 destruct Hd as [|hd [|hd2 Hd]];try discriminate Len.
 destruct (frz0_mg hd q I p g m ltac:(lia) M B L P1 G B0) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - exact (frz0_sk _ _ _ _ _ _ E).
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. nia.
Qed.
Lemma units_two r P h q s p :
 rOK r -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) KE h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) KE h (q+p) 2 d.
Proof.
 intros R0 L J Q U F.
 exact (scale_six r P KE h p ltac:(unfold rOK in R0;lia) L ltac:(discriminate) ltac:(lia) q s Q U F).
Qed.
Definition vzero (s:sst) (p:nat) (g:N) : option sst :=
 match vfrz0 s p g with
 | Some u => match vtrain u (dtsN p) with
             | Some v => vend v false (g-bnE p)
             | None => None end
 | None => None end.
Theorem zero_word r P p q s g :
 rOK r -> 128<=P -> 1<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> (bnE p<=g)%N ->
 (BQ (q+p+1)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
 margin r (p4 P) KE 1 q 0 s ->
 exists a,vzero s p g=Some a /\ margin r (p4 P) K1 0 (q+p+3) (rN (g-bnE p)) a.
Proof.
 intros R0 L J Q U Rm Sc G Gp H.
 pose proof (big_price _ L) as X.
 destruct (zero_e r _ q p s g R0 X ltac:(lia) Rm Sc ltac:(lia) G H) as (a & Eq & Next).
 destruct (units_two r P 0 (S q) a p R0 L J ltac:(lia) ltac:(lia) Next) as (d & V & Last).
 destruct (end_false r _ 0 (S q+p) d (g-bnE p)%N R0 X ltac:(lia)
   ltac:(replace (S q+p) with (q+p+1) by lia;exact Gp) Last) as (y & O & End).
 exists y. split;[|replace (q+p+3) with (S q+p+2) by lia;exact End]. unfold vzero. rewrite Eq,V. exact O.
Qed.
Theorem zero_motion s p g a : vzero s p g=Some a ->
 StepM s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vzero. intro H.
 destruct (vfrz0 s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 assert (OK:StepOKC s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a).
 { pose proof (StepOKC_trans u _ _ v _ _ a (vtrainC_ok (dtsN p) u v E2) (vendC_ok v false (g-bnE p) a H)) as B.
   intros W G HR l n r. destruct (vfrz0_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
   destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2,G2,n2. split;[exact HR2|]. split.
   - eapply evstep_trans;[exact R1|exact R2].
   - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia. }
 split;[exact OK|]. intro A.
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (vfrz0_ok s p g u E1 W G R 0inf 0 0inf)
   as (X & Y & n & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ E2) as T. rewrite dtsN_length in T.
 pose proof (end_rank _ _ _ _ H) as ER.
 assert (WK:rank s<=rank u<=rank s+2 /\ canStart s /\ (bnE p<=g)%N).
 { clear -E1. destruct s as [[[k hd] q] I]. unfold vfrz0 in E1. destruct k;try discriminate E1.
   destruct hd as [|x [|y hd]];try discriminate E1.
   destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres I) 0)) eqn:C0;[|discriminate].
   apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg.
   split;[|split;[|exact Hg]].
   - price_branches E1.
   - lower_cases E1. }
 destruct WK as (WK & FL & Hg).
 assert (WP:(Z.of_nat (length (fzBL p (N.to_nat g)))<=68*p4 p+Z.of_N (g-bnE p))%Z).
 { pose proof (lin3e758_width.cell_rate p) as CR. pose proof (frz_room0 p) as HN.
   unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
 exact (frozen_cost s p (g-bnE p)%N _ v a A FL ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E2) H) WP).
Qed.
