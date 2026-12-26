(* lin3xv7_num (lin3xv7, 2026-12-25): THE NUMBERS OF THE LADDER lin3xu2_core.cascade AT ANY RUNG j (a variable).
   A rung is strip j of lin3xu2 (15 A between (512 - 160/4^j) X and (512 - 40/4^j) X).  Its last state is the strip-0 state of the LOWERED price x_j = lowered P j x, so lin3xu3_num's numbers apply to it:
   cost_half   : every register size the walk meets costs at most 4^(P/2);
   shortE_strip: the value of the short child does not depend on the rung;
   rung_token  : the last gap, residue 0 mod 4, at least X;
   rung_rest   : the room behind the word grows with the rung: if the rest of the fee holds the word of rung 0 it holds the word of rung j;
   rung_sum    : THE GAP SUM of the tape after the visit. *)
From L3 Require lin3xu9_visit lin3xd0_room lin3xu3_num lin3xu9_price lin3xu9_mark lin3e707_cost.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3exk_contact lin3e775_law lin3e525_tick lin3e767_cross.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall.
From L3 Require Import lin3e777_clock lin3xu2_fall lin3xu2_core lin3xu9_res.
From L3 Require Import lin3e774_switch lin3e28_merge lin3e35_cst lin3e17_abs lin3e15_psi lin3e775_short lin3e774_tail.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From L3 Require Import lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark lin3e775_clock lin3e777_clock lin3xu2_seed.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
From L3 Require Import lin3xu9_res lin3xu9_cast lin3xu9_mark.
From L3 Require Import lin3e777_child lin3xu9_mark lin3xu3_num.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation rN := lin3e105_skel.rN.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR BQ p4 LpN cK qK.
Lemma cost_half P q : (512<=P)%nat -> (q<=lin3e714_train.limit P)%nat -> BQ q<=p4 (P/2).
Proof.
 unfold lin3e714_train.limit. intros L Q. set (y:=(P/2)%nat). set (z:=(y/2)%nat).
 assert (Dv:(P<=4*z+3 /\ 128<=z)%nat).
 { pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). unfold z,y in *. lia. }
 pose proof (lin3e123_tg.pow4_grow z ltac:(lia)) as A. change (2^43) with 8796093022208 in A.
 pose proof (lin3e707_cost.half_square y) as D. fold z in D. cbv zeta in D.
 pose proof (lin3e123_tg.BQ_poly q) as F.
 assert (N:Z.of_nat q+2<=400*(Z.of_nat z+2)^2).
 { assert (T:(4*P+16+1<=20*(z+2))%nat) by lia. rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
   assert (S1:(Z.of_nat (4*P+16)+1)^2<=(20*(Z.of_nat z+2))^2) by (apply Z.pow_le_mono_l;lia). clear A D F. set (w:=Z.of_nat (4*P+16)) in *. nia. }
 assert (B:(Z.of_nat q+2)^4<=(400*(Z.of_nat z+2)^2)^4) by (apply Z.pow_le_mono_l;lia).
 assert (C:0<=(Z.of_nat z+2)^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*(Z.of_nat z+2)^4)*(8796093022208*(Z.of_nat z+2)^4)<=2*p4 z*(2*p4 z)) by (apply Z.mul_le_mono_nonneg;lia).
 replace ((400*(Z.of_nat z+2)^2)^4) with (25600000000*((Z.of_nat z+2)^4*(Z.of_nat z+2)^4)) in B by ring.
 replace (2*p4 z*(2*p4 z)) with (4*(p4 z*p4 z)) in Sq by ring. rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
Lemma shortE_down q n T : (2<=q+n)%nat -> shortE q n T=shortE (S q) n T.
Proof.
 intro H. pose proof (token_down q n T H) as K. unfold shortToken in K. lia.
Qed.
Theorem shortE_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortE (P-j+(P-n)) n T=shortE (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|]. rewrite <-IH by lia. rewrite shortE_down by lia. f_equal. lia.
Qed.
(* the lowered price is in the band of rung 0 *)
Lemma lowered_band P j x : (j<P)%nat -> x mod 4=3 -> onStrip P j x ->
 let y:=lowered P j x in y mod 4=3 /\ 352*scale P<15*chargeAt P y /\ switchBand P y /\ 3*x=3*y+2*scale (S P)-2*scale (S P-j).
Proof.
 intros J M (Lo & Hi) y. pose proof (lowered_seed P j x) as E. fold y in E. pose proof (raise_closed j P ltac:(lia)) as R. pose proof (scale_pos P) as X0.
 rewrite (raise_last j P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (scale_mono (S (P-j)) (S P) ltac:(lia)) as Mn. rewrite (scaleS P) in Mn. unfold switchBand,lowStart in *.
 assert (R4:4*(x-y)=raise P j).
 { unfold chargeAt in E. lia. }
 assert (Md:raise P j mod 16=0).
 { assert (Q:exists c,scale (S P)=16*c /\ exists e,scale (S P-j)=16*e).
   { destruct (scale_div 2 (S P) ltac:(lia)) as [c C]. destruct (scale_div 2 (S P-j) ltac:(lia)) as [e W]. change (scale 2) with 16 in C,W. exists c. split;[lia|]. exists e. lia. }
   destruct Q as (c & C & e & W). rewrite C,W in R. pose proof (Z.div_mod (raise P j) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (raise P j) 16 ltac:(lia)). lia. }
 split;[pose proof (Z.div_mod (raise P j) 16 ltac:(lia));lia|]. split;[lia|]. split;[lia|]. lia.
Qed.
Lemma lowered_stop P j x n T ws q v : (1<=P)%nat -> (j<P)%nat -> x mod 4=3 -> onStrip P j x -> fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 stopAt P n T.
Proof.
 intros P1 J M On (_ & _ & _ & N & _ & Ng & Sk) Nl. destruct (lowered_band P j x J M On) as (_ & Lo & Hi & _). set (y:=lowered P j x) in *.
 assert (M4:lowStart P y mod 4=0) by (exact (lin3xu9_visit.low_mod P y P1)).
 pose proof (seek_edge P (lowStart P y) (KR P-3*y+6) M4) as Se. unfold priceSeek in Sk. destruct (seek P (lowStart P y) (KR P-3*y+6)) as [[u Y] w]. cbn [fst] in Sk. injection Sk as En Et. subst u Y.
 unfold marginSize in Ng. pose proof (scale_pos n) as N0. split;[lia|]. split;[exact Nl|]. split;[lia|].
 destruct Se as [[(E1 & E2)|B] _].
 - subst n. rewrite E2. unfold switchBand in Hi. unfold lowStart. lia.
 - rewrite scaleS in B. lia.
Qed.
Theorem rung_token P j x n T ws q v : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> (j<P)%nat -> 0<=lowered P j x -> x mod 4=3 -> onStrip P j x ->
 fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 (rN (Z.to_N (shortToken q n T-2))=0%nat /\ p4 P<=Z.of_N (Z.to_N (shortToken q n T-2))<=64*p4 (Pnx P)) /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0.
Proof.
 intros R Ch M4 J Y0 X3 On F Nl. pose proof (proj1 R) as Big. pose proof (lowered_stop P j x n T ws q v ltac:(lia) J X3 On F Nl) as St.
 destruct (lowered_band P j x J X3 On) as (Y3 & Lo & Hi & _). destruct F as (_ & _ & _ & N & Q & _ & Sk). set (y:=lowered P j x) in *.
 destruct (priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (back_marks P y n T w R Ch M4 Y3 Y0 Lo Hi E St) as ((_ & Mk) & Cb & C4 & _).
 replace q with (P-j+(P-n))%nat by lia. rewrite (token_strip P n T j ltac:(lia) ltac:(lia) ltac:(lia)). exact (conj Mk (conj Cb C4)).
Qed.
(* the room behind the word of size p *)
Definition roomAt P p (g1:N) (r:nat) : Prop := (bnE p<=g1)%N /\ rN (g1-bnE p)=r /\ p4 P<=Z.of_N (g1-bnE p)<=64*p4 (Pnx P).
Definition restRung (g:N) q n T : N := Z.to_N (Z.of_N g-4-shortCost q n T).
Theorem rung_rest P j n T g r : (2<=P)%nat -> (j<P)%nat -> (1<=n<=P)%nat -> (r<4)%nat -> Z.of_N g<=64*p4 (Pnx P) -> 0<=shortCost (P+(P-n)) n T ->
 roomAt P (2*P+2) (restRung g (P+(P-n)) n T) r -> roomAt P (2*P+2-j) (restRung g (P-j+(P-n)) n T) r.
Proof.
 intros P2 J N R4 Up C0 (A & B & C). unfold restRung in *.
 destruct (lin3xu9_price.cost_sum (P+(P-n)) n T ltac:(lia)) as (_ & (E0 & E0u) & _ & S0). replace (P+(P-n)+n+2)%nat with (2*P+2)%nat in S0 by lia.
 destruct (lin3xu9_price.cost_sum (P-j+(P-n)) n T ltac:(lia)) as (_ & (E1 & E2) & _ & S1). replace (P-j+(P-n)+n+2)%nat with (2*P+2-j)%nat in S1,E2 by lia.
 rewrite (shortE_strip P n T j ltac:(lia) ltac:(lia) P2) in *.
 pose proof (label_mono (2*P+2-j) (2*P+2) ltac:(lia)) as Lm.
 set (c0:=shortCost (P+(P-n)) n T) in *. set (c1:=shortCost (P-j+(P-n)) n T) in *. set (e:=shortE (P+(P-n)) n T) in *.
 set (l0:=Z.of_N (LpN (2*P+2))) in *. set (l1:=Z.of_N (LpN (2*P+2-j))) in *. pose proof (N2Z.is_nonneg (LpN (2*P+2-j))) as Ln. fold l1 in Ln.
 assert (P0:0<p4 P) by (rewrite lin3e93_sweep.p4_eq;apply Z.pow_pos_nonneg;lia).
 apply N2Z.inj_le in A.
 assert (G0:Z.of_N (Z.to_N (Z.of_N g-4-c0))=Z.of_N g-4-c0) by lia. rewrite N2Z.inj_sub in C by lia. rewrite G0 in *.
 assert (G1:Z.of_N g-4-c1-Z.of_N (bnE (2*P+2-j))=Z.of_N g-4-c0-Z.of_N (bnE (2*P+2))+8*(l0-l1)) by lia.
 assert (H1:Z.of_N (Z.to_N (Z.of_N g-4-c1))=Z.of_N g-4-c1) by lia.
 assert (A1:(bnE (2*P+2-j)<=Z.to_N (Z.of_N g-4-c1))%N) by (apply N2Z.inj_le;rewrite H1;lia).
 split;[exact A1|]. rewrite (N2Z.inj_sub _ _ A1),H1,G1.
 assert (Le0:(bnE (2*P+2)<=Z.to_N (Z.of_N g-4-c0))%N) by (apply N2Z.inj_le;lia).
 split.
 - apply (rN_of _ r R4). apply (rN_of _ r R4) in B. rewrite (N2Z.inj_sub _ _ Le0),G0 in B. rewrite (N2Z.inj_sub _ _ A1),H1,G1,<-B.
   replace (8*(l0-l1)) with (2*(l0-l1)*4) by ring. apply Z.mod_add. lia.
 - pose proof (N2Z.is_nonneg (bnE (2*P+2-j))) as Bn. pose proof (LpN_lin (2*P+2-j)) as Ll. fold l1 in Ll.
   assert (0<=e+8*l1+8) by lia. lia.
Qed.
(* THE GAP SUM.  sumZ adds the raw labels (each gap on the tape is its label minus 2). *)
Definition sumZ (l:list Z) : Z := List.fold_right Z.add 0 l.
Lemma seek_sum n : forall T v,let '(u,Y,w):=seek n T v in 3*(w-Y)+8*scale u=3*(v-T)+8*scale n.
Proof.
 induction n as [|n IH];intros T v;cbn [seek];[reflexivity|]. destruct (Z.ltb_spec T 0);[reflexivity|].
 specialize (IH (4*T-2*scale (S n)) (v+3*T)). destruct (seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w]. rewrite IH,scaleS. ring.
Qed.
Lemma label_scale q : 6*Z.of_N (LpN q)+2=2*scale (S q).
Proof. pose proof (pow4_L q) as E. change (4^Z.of_nat (S q)) with (scale (S q)) in E. lia. Qed.
(* one more rung adds the marker 6 L_q + 2 and raises the value by the same amount: the sum does not see the rung *)
Lemma later_sum j : forall q n T v,let '(ws,(_,u,Y,w)):=later j q n T v in 3*(sumZ ws+w-Y)+8*scale u=3*(v-T)+8*scale n.
Proof.
 induction j as [|j IH];intros q n T v;cbn [later sumZ List.fold_right];[ring|].
 pose proof (seek_sum n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as E. rewrite label_scale in *.
 destruct (seek n (T+2*scale (S q)) (2*scale (S q))) as [[u0 Y0] w0]. specialize (IH (q-1+(n-u0))%nat u0 Y0 w0).
 destruct (later j (q-1+(n-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]]. cbn [sumZ List.fold_right]. fold (sumZ ws). lia.
Qed.
Theorem rung_sum P j x : let '(ws,(q,n,T,v)):=cascade P j x in (1<=n<=P)%nat -> q=(P-j+(P-n))%nat -> (j<=P)%nat -> (2<=P)%nat ->
 3*(sumZ ws+v+shortToken q n T)=3*(KR P-3*x+6-lowStart P x)+8*scale P+3*shortE (P+(P-n)) n T+22.
Proof.
 pose proof (seek_sum P (lowStart P x) (KR P-3*x+6)) as E. unfold cascade,priceSeek. destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 pose proof (later_sum j (P+(P-n0)) n0 T0 v0) as L. destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]]. intros N -> J P2.
 rewrite (token_strip P n T j ltac:(lia) J P2). pose proof (token_form P n T N) as F. cbv zeta in F. lia.
Qed.
