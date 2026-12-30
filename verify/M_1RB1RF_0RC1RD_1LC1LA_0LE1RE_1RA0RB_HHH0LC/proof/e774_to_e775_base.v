(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d0_to_e18_cycle d18_to_d26_hand e15_to_e17_bval e22_aend_to_aend e28_to_e28_merge e29_to_e55_aoff e35_to_e702_origin
 e772_bounds_to_bounds e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_residue.
Import lin3e772_index.
Local Open Scope Z_scope.
Definition scale (p:nat) := 4^Z.of_nat p.
Lemma scaleS p : scale (S p)=4*scale p.
Proof. unfold scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma scale_add p n : scale (p+n)=scale p*scale n.
Proof. unfold scale. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma scale_pos p : 0<scale p.
Proof. unfold scale. apply Z.pow_pos_nonneg;lia. Qed.
Lemma scale_div n p : (n<=p)%nat -> exists z,scale p=z*scale n.
Proof. intro H. exists (scale (p-n)). rewrite <-scale_add. f_equal. lia. Qed.
Definition middle P x :=
 112*scale P<15*chargeAt P x /\ chargeAt P x<8*scale P+3*Z.of_nat P+12.
Definition startT P x := 8*scale P-chargeAt P x.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
End lin3e774_residue.

Module lin3e774_switch.
Import lin3r_rules lin3t_round lin3b1_jump lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e22_aend
 lin3e29_stop lin3e772_res lin3e35_hcr lin3e774_residue.
Local Open Scope N_scope.
Definition topWord q := blkN q (LpN q-1).
Definition aim w G := (Ev w-Z.of_N (G-2))%Z.
Definition lowering (q:nat) w := (idx w+1)%N.
Definition debit q w := usedFN (FO q t1) (stOf q true (idx w)) (lowering q w).
Lemma top_ok q : (1<=q)%nat ->
 okG (topWord q) /\ length (topWord q)=q /\ idx (topWord q)=LpN q-1 /\ 1<=idx (topWord q).
Proof.
 intro H. destruct q;[lia|]. pose proof (LpN_pos q).
 unfold topWord. rewrite idx_blkN by (rewrite LpN_S;lia).
 split;[apply blk_okG;rewrite LpN_S;lia|]. rewrite blkN_length. rewrite LpN_S. split;lia.
Qed.
Lemma switch_cost q w : (1<=q)%nat -> okG w -> length w=q -> 1<=idx w ->
 let W:=topWord q in let d:=debit q w in
 (Z.of_N d=Ev w-Ev W+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d.
Proof.
 intros Q K L I W d.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (okG_blk w K) as (F & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (B:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 pose proof (used_psi (FO q t1) _ _ (or_intror eq_refl) R (proj1 B)) as E.
 rewrite (proj2 B),(stOf_psi_G _ _ _ K L I),(stOf_psi_G _ _ _ Kw Lw Iw) in E.
 fold (debit q w) in E. fold d in E. pose proof (Kc_tf q) as C. rewrite p4_NZ in C. fold (scale (S q)) in C.
 split;[lia|]. pose proof (idx3 w F) as T. pose proof (idx3 W (okG_fex _ Kw)) as U.
 rewrite L in T. rewrite Lw in U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
 unfold lowering. lia.
Qed.
Theorem switch_run q w G :
 let W:=topWord q in let d:=debit q w in
 (1<=q)%nat -> okG w -> length w=q -> 1<=idx w -> 6<=G ->
 (aim w G<= -(5*Z.of_nat q+8))%Z ->
 d+6<=G /\ aim W (G-d)=(aim w G+scale (S q))%Z /\
 3*lowering q w+cellsW W+1=cellsW w+d /\
 forall l n rr,
 cfgR l n (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
 cfgR l (3*N.to_nat (lowering q w)+n) (reg false W) (tc t1 *> [S0]^^(N.to_nat (G-d)) *> rr).
Proof.
 intros W d Q K L I H Neg.
 destruct (top_ok q Q) as (Kw & Lw & X & Iw). fold W in Kw,Lw,X,Iw.
 destruct (switch_cost q w Q K L I) as [C D]. fold W d in C,D.
 assert (B:d+6<=G).
 { pose proof (cellsW_le3 W) as M. pose proof (idx3 W (okG_fex _ Kw)) as U.
   rewrite Lw in M,U. pose proof (pow4_L q) as V. fold (scale (S q)) in V.
   unfold aim in Neg. lia. }
 split;[exact B|]. split;[unfold aim;lia|]. split;[exact D|].
 intros l n rr. destruct (okG_blk w K) as (_ & A & _). rewrite L in A.
 destruct (stOf_spec q true (idx w) A I) as (_ & _ & _ & R).
 assert (J:lowering q w<=stOf q true (idx w) /\
         stOf q true (idx w)-lowering q w=stOf q false (idx W)).
 { unfold stOf,offR,lowering. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
 destruct (phi_jump_N (FO q t1) _ _ G l n rr (or_intror eq_refl) R (proj1 J) ltac:(change (d<=G);lia))
  as (m & _ & Y).
 destruct (reg_phi q true w K L I) as [A1 A2]. destruct (reg_phi q false W Kw Lw Iw) as [B1 B2].
 rewrite (proj2 J),A1,A2,B1,B2 in Y. apply multistep_evstep_iff. exists m. exact Y.
Qed.
End lin3e774_switch.

Module lin3e775_drop.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e27_merge lin3e774_residue
 lin3e774_switch lin3e35_hcr lin3e9_inv lin3e35_kap lin3e35_cst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition childWord q := blkN q (LpN q-3).
Lemma successor_kap q : (1<=q)%nat ->
 (kapG 1 (S q)=1+kapG 2 q)%N.
Proof.
 intro H. pose proof (LpN_ge5 q H).
 exact (kapG_split q 1 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma low_correction q : (1<=q)%nat ->
 Cw (S q) false= -2*Z.of_nat q-Z.of_N (kapG 3 q)-10.
Proof.
 intro H. unfold Cw,Kc,offR. cbn [isOdd levF baseF tlen tc length regN N.eqb Pos.eqb].
 rewrite psiO_gen,uE_zero,(cQ_gen q H),successor_kap by lia. lia.
Qed.
Lemma child_top q : (1<=q)%nat ->
 let w:=childWord q in
 okG w /\ length w=q /\ idx w=(LpN q-3)%N /\ (1<=idx w)%N /\
 Ev w=scale (S q)+Cw (S q) false.
Proof.
 intros H w. pose proof (LpN_ge5 q H) as B.
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=q) by apply blkN_length.
 assert (I:idx w=(LpN q-3)%N) by (apply idx_blkN;lia).
 split;[exact K|]. split;[exact L|]. split;[exact I|]. split;[lia|].
 pose proof (idx3 w (okG_fex w K)) as D. rewrite L,I in D.
 rewrite low_correction by lia. unfold scale. pose proof (pow4_L q).
 change (cellsW w) with (kapG 3 q) in D. lia.
Qed.
Lemma child_entry q : (1<=q)%nat ->
 enc (phiO q (2*Lp q-2))=reg true (childWord q).
Proof.
 intro H. destruct (child_top q H) as (K & L & I & J & _).
 pose proof (proj1 (reg_phi q true _ K L J)) as E.
 rewrite (proj1 (phiFN_O _ _)),I in E. unfold stOf,offR in E.
 cbn [isOdd levF regN N.eqb Pos.eqb] in E.
 pose proof (LpN_ge5 q H). rewrite LpN_eq in *.
 replace (N.to_nat (N.of_nat (Lp q)-3+(N.of_nat (Lp q)+1))) with (2*Lp q-2)%nat in E by lia.
 exact E.
Qed.
Definition reserve q T := -T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8.
Theorem child_shift q T g : (1<=q)%nat ->
 Z.of_N g=reserve q T -> (2<=g)%N ->
 aim (childWord q) g=T+scale (S q).
Proof.
 intros H E B. destruct (child_top q H) as (_ & _ & _ & _ & D).
 rewrite low_correction in D by lia. unfold reserve in E. unfold aim. lia.
Qed.
End lin3e775_drop.

Module lin3e775_base.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val
 lin3e27_merge lin3e28_merge lin3e774_switch lin3e775_drop.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition lowAim q a G := Z.of_N (bOf (S q) a)+Cw (S q) false-Z.of_N (G-2).
Definition label (a b:N) := 6+3*Z.of_N a+Z.of_N b.
(* The head chooses a half of the register. The word and its price
   inside that half do not change. *)
Definition at_head q (hb:bool) (a:N) := if hb then (a+LpN (S q))%N else a.
Lemma low_word q w : okG w -> length w=S q -> (1<=idx w)%N ->
 let a:=(idx w+1)%N in
 (2<=a<=LpN (S q))%N /\
 (forall hb,enc (phiO (S q) (N.to_nat (at_head q hb a)))=reg hb w) /\
 Ev w=Z.of_N (bOf (S q) a)+Cw (S q) false.
Proof.
 intros K L I a. destruct (okG_blk w K) as (_ & B & E). rewrite L in B,E.
 assert (D:(2<=a<=LpN (S q))%N) by (unfold a;lia).
 split;[exact D|]. split.
 - intro hb. pose proof (proj1 (reg_phi _ hb _ K L I)) as R.
   rewrite (proj1 (phiFN_O _ _)) in R.
   replace (at_head q hb a) with (stOf (S q) hb (idx w));[exact R|].
   destruct hb;unfold stOf,lin3r20_jumpc.offR,a;cbn [at_head lin3r20_round.isOdd regN lin3r20_round.levF N.eqb Pos.eqb];lia.
 - pose proof (entry_Ev (S q) a (Z.of_N (bOf (S q) a)) 0) as F.
   rewrite (proj2 (N.ltb_ge _ _) (proj2 D)) in F. cbv zeta in F.
   replace (a-1)%N with (idx w) in F by (unfold a;lia).
   specialize (F I B ltac:(lia)). rewrite E in F. lia.
Qed.
Lemma low_represent q a G : (2<=a<=LpN (S q))%N ->
 exists w, okG w /\ length w=S q /\ (1<=idx w)%N /\ (idx w+1=a)%N /\
 (forall hb,enc (phiO (S q) (N.to_nat (at_head q hb a)))=reg hb w) /\ aim w G=lowAim q a G.
Proof.
 intro H. set (w:=blkN (S q) (a-1)).
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=S q) by apply blkN_length.
 assert (E:idx w=(a-1)%N) by (apply idx_blkN;lia).
 assert (I:(1<=idx w)%N) by lia.
 destruct (low_word q w K L I) as (_ & Reg & V).
 replace (idx w+1)%N with a in Reg,V by lia.
 exists w. split;[exact K|]. split;[exact L|]. split;[exact I|].
 split;[lia|]. split;[exact Reg|]. unfold aim,lowAim. lia.
Qed.
Lemma descent_gap q a G :
 (1<=q)%nat -> (6<=G)%N ->
 Z.of_N G-Z.of_N (bOf (S q) a)=reserve q (lowAim q a G).
Proof.
 intros H B. unfold reserve,lowAim. rewrite low_correction by lia. lia.
Qed.
Definition pos q a b G n l rr :=
 cfgR l (N.to_nat b) (enc (phiO (S q) (N.to_nat a)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Definition freshAt q n T v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) 2 (reg true (childWord q))
    (tc t1 *> [S0]^^(Z.to_nat (reserve q T)) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem low_descent q a b G n :
 (1<=q)%nat -> (a<=2*LpN (S q))%N -> (6<=G)%N ->
 0<=reserve q (lowAim q a G) ->
 forall l rr,pos q a b G n l rr -[tm]->* freshAt q n (lowAim q a G) (label a b) l rr.
Proof.
 intros H B D U l rr. pose proof (descent_gap q a G H D) as V.
 pose proof (flevel_bOf (S q) a G ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (lin3s3_fdesc.flevel_spec (S q) t1 a G _ l (N.to_nat b)
   (trainR (map N.to_nat (dtsN n)) rr) (or_intror eq_refl) ltac:(lia) B E)) as R.
 replace (S q-1)%nat with q in R by lia. rewrite child_entry in R by lia.
 unfold pos,freshAt,label.
 replace (Z.to_nat (6+3*Z.of_N a+Z.of_N b)) with (6+3*N.to_nat a+N.to_nat b)%nat by lia.
 replace (Z.to_nat (reserve q (lowAim q a G))) with (N.to_nat (G-bOf (S q) a)) by lia.
 exact R.
Qed.
End lin3e775_base.
