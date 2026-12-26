From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e17_val lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e107_sweep lin3e107_cons.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e133_foldv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lval mqZ mdZ mrZ mfZ.
Definition ivS (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szS (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition rho (s:sst) : nat := let '(k,Hd,q,_) := s in (2*q+length Hd+(if isV k then 0 else 2))%nat.
Definition Phi (s:sst) : Z := 16384*2^(Z.of_nat (rho s)).
Definition Law (s:sst) (len:nat) (s':sst) : Prop := 16*ivS s'+Z.of_nat len<=16*ivS s+Phi s'-Phi s.
Lemma Law_refl s : Law s 0 s.
Proof. unfold Law. lia. Qed.
Lemma Law_trans s a s1 b s2 : Law s a s1 -> Law s1 b s2 -> Law s (a+b) s2.
Proof. unfold Law. lia. Qed.
Lemma p4_gt q : 0<p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_suc q : p4 (S q)=4*p4 q.
Proof. rewrite !p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma phi_ge s : 16384*p4 (szS s)<=Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. unfold Phi. cbn [szS rho].
 assert (p4 q<=2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))).
 { rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma phi_step s s' : (rho s+1<=rho s')%nat -> 2*Phi s<=Phi s'.
Proof.
 intro H. unfold Phi.
 assert (2*2^Z.of_nat (rho s)<=2^Z.of_nat (rho s')).
 { rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma law_key s s' c : (rho s+1<=rho s')%nat -> 16*ivS s'+c-16*ivS s<=16384*p4 (szS s) ->
 16*ivS s'+c<=16*ivS s+Phi s'-Phi s.
Proof. intros H A. pose proof (phi_step s s' H). pose proof (phi_ge s). lia. Qed.
Lemma Ew_ub W : Ew W<=4^Z.of_nat (S (length W))-4.
Proof.
 induction W as [|x v IH].
 - cbn [Ew length]. change (4^Z.of_nat 1) with 4. lia.
 - cbn [Ew length]. rewrite (p4S (S (length v))).
   assert (0<4^Z.of_nat (S (length v))) by (apply Z.pow_pos_nonneg;lia).
   set (P:=4^Z.of_nat (S (length v))) in *. destruct x;cbn [edg];lia.
Qed.
Lemma rep_up k Hd q Iv W G : Rep (k,Hd,q,Iv) W G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (Hne & LW & HH & HE). split;[exact HH|].
 pose proof (Ew_ub W) as U. unfold Eh in HE. rewrite LW in *. rewrite p4_eq.
 rewrite (p4S q) in *. assert (0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=hv Hd) by (destruct Hd as [|a [|b t]];cbn [hv];lia).
 assert (0<=hv Hd*(4*4^Z.of_nat q)) by nia. lia.
Qed.
Lemma low_iv Hd q Iv : hok Hd=true -> -4<=lval Hd q Iv -> -7-4*p4 q<=Iv.
Proof.
 Local Transparent lval.
 unfold lval,bres. intros HH L. pose proof (Z.mod_pos_bound (-Iv) 4 ltac:(lia)) as B.
 pose proof (p4_gt q) as P. rewrite p4_suc in L.
 destruct Hd as [|a [|c t]];cbn [hok hv] in *;[lia| |discriminate].
 apply Nat.leb_le in HH. assert (Z.of_nat a*(4*p4 q)<=4*p4 q) by nia. lia.
 Local Opaque lval.
Qed.
Lemma bres_lt Iv : (bres Iv<4)%nat.
Proof. destruct (bres_spec Iv) as (d & _ & B). exact B. Qed.
Ltac brk H :=
 repeat (match type of H with context[match ?x with _ => _ end] => destruct x eqn:? end;try discriminate H).
Ltac props :=
 repeat match goal with
 | E:(_ && _)%bool=true |- _ => apply andb_prop in E;destruct E
 | E:(_ <=? _)%Z=true |- _ => apply Z.leb_le in E
 | E:(_ <? _)%Z=true |- _ => apply Z.ltb_lt in E
 | E:(_ <=? _)%nat=true |- _ => apply Nat.leb_le in E
 | E:(_ <? _)%nat=true |- _ => apply Nat.ltb_lt in E
 end.
Ltac getS H s' := apply (f_equal (fun o => match o with Some x => x | None => s' end)) in H;cbv beta iota in H;subst s'.
Ltac fin HH q :=
 first [cbn [hok] in HH;discriminate HH
 |apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vmk_law s h s' W G : vmk s h=Some s' -> Rep s W G -> Law s (6+N.to_nat h) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vmk in H. cbv zeta in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vend_law s o g s' W G : vend s o g=Some s' -> Rep s W G -> Law s (length (endc o)+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vend in H. cbv zeta in H.
 assert (EL:(length (endc o)<=15)%nat) by (destruct o;cbv;lia). revert EL. generalize (length (endc o)). intros c EL.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vendV_law s g s' W G : vendV s g=Some s' -> Rep s W G -> Law s (10+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vendV in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma cellsB p g2 : bchk p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneed p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intro H. destruct (bchk_ok p g2 H) as (Hp & Hg & _ & HN).
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *. pose proof (Lp_ge p). rewrite LpN_eq. lia.
Qed.
Lemma cellsV p g2 : bchkV p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedV p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkV_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Lemma cellsG p g2 : bchkG p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedG p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkG_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Ltac cells :=
 repeat match goal with
 | E:bchk ?p ?g=true |- _ => pose proof (cellsB p g E);clear E
 | E:bchkV ?p ?g=true |- _ => pose proof (cellsV p g E);clear E
 | E:bchkG ?p ?g=true |- _ => pose proof (cellsG p g E);clear E
 end.
Ltac fin2 HH q :=
 first [cbn [hok] in HH;discriminate HH
 |match goal with |- 16*ivS ?s1+?A<=16*ivS ?s+?B+Phi _-Phi _ =>
    enough (16*ivS s1+(A-B)<=16*ivS s+Phi s1-Phi s) by lia end;
  apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vfrzX_law s p g2 s1 W G : vfrzX s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pX s p) (N.to_nat (g2-bnX s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold vfrzX in H. cbv zeta in H.
 destruct k;cbn [pX bnX kOf isV];[unfold vfrz in H;cbv zeta in H| |];
  brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzZ_law s p g2 s1 W G : vfrzZ s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pZ s p) (N.to_nat (g2-bnZ s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzZ in H. unfold pZ,bnZ,isZ.
 destruct k;try exact (vfrzX_law _ p g2 s1 W G H HR).
 destruct (Nat.eqb (bres Iv) 2) eqn:CO;[|exact (vfrzX_law _ p g2 s1 W G H HR)].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold frz2F in H.
 brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzW_law s p g2 s1 W G : vfrzW s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pW s p) (N.to_nat (g2-bnW s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzW in H. unfold pW,bnW,isW.
 destruct k;try exact (vfrzZ_law _ p g2 s1 W G H HR).
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frz1F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frzv3F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzV_law p s s1 W G g : vfrzV p s=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (8*Lp p+4*p+14+g)<=16*ivS s+Z.of_nat (tlenN (dtsN p)+(10+g))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzV in H.
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL.
 pose proof (Lp_ge p) as LG. pose proof (LpN_eq p) as LE.
 destruct k;try discriminate H.
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|discriminate H]. unfold frz1F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|discriminate H]. unfold frzv3F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
Qed.
