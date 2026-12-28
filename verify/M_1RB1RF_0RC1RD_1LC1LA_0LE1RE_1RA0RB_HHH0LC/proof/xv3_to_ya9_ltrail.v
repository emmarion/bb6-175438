(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall e12_to_e12_place
 e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e20_to_xh4_ser e21_to_e196_balance e227_to_e373_lift e270_to_e615_leaf e331_to_e709_stage
 e35_to_e702_origin e37_to_e127_toti e450_to_xw2_fold e478_to_f03_fits e494_to_h10_route e51_to_z07_low e623_to_w03_size e702_to_xu6_ser e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e94_to_e134_era.
From L3 Require lin3xe0_trail lin3xw6b_core.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xv3_lwin.
(* The late lean place, numbers, for every level.
   Y = Yq k i j is the amount behind a trail token t = tokJ k i j whose closing gap is 6 LpN PK.  With a = 2^pK k, X = 4^PK = 16 a^4:
   df = 4 (t-14)/3 + 12 - 6 LpN PK is the room deficit of the lean place at the top depth K = PK-1. *)
(* The room deficit df above as a function of the token t. *)
Import lin3b1_jump lin3e35_kap lin3e37_lean.
Definition dfOf k (t:Z) : Z := 4*((t-14)/3)+12-Z.of_N (L6K k).
Lemma LpN_le n m : (n<=m)%nat -> 3*Z.of_N (LpN n)+1<=3*Z.of_N (LpN m)+1.
Proof. intro H. rewrite <-!lin3e35_hcr.pow4_L. apply Z.pow_le_mono_r;lia. Qed.
End lin3xv3_lwin.

Module lin3xw6_chain.
(* The m-step nested late window, numbers and the fall chain, the nesting depth a variable (the list es of fall lengths has m+1 entries).
   chainW k p L d es: a fresh climber of level L with deficit d in front of the train-A gaps 6 LpN (p-1), 6 LpN (p-2), ...
   step e::es': it falls e levels to L' = L-e (Kd L'+Tthr L' <= d <= UKg L', marker 3d-12 >= X0, L' > P0K), pays 4d-12 out of 6 LpN (p-1)
   and stands with deficit d' = 4d - 12 - 6 LpN (p-1) <= UKg L'; the last entry is followed by the closing gap -d' >= X0.
   chain_fall: the Fall chain of lin3xv8_fall; chain_facts: everything the reading needs (broad markers, residues, size length bs + Lf). fallOK (over lin3xe0_trail.headOK): the interface for the trail, site, walk, read and stop files. *)
Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death
 lin3xv8_fall lin3e24_law lin3e17_val.
Local Notation LpF := lin3e0_fastphi.LpF.
Fixpoint chainW k (p L:nat) (d:Z) (es:list nat) : Prop :=
 match es with
 | [] => p4 (P0K k)<=-d
 | e::es' => let L':=(L-e)%nat in let d':=4*d-12-6*Z.of_N (LpN (p-1)) in
   (P0K k+2<=p)%nat /\ (e<=L)%nat /\ (P0K k<L')%nat /\ Kd L'+Tthr L'<=d<=UKg L' /\ d'<=UKg L' /\ p4 (P0K k)+12<=3*d /\ chainW k (p-1) L' d' es'
 end.
Fixpoint chainBs (p L:nat) (d:Z) (es:list nat) : list N :=
 match es with
 | [] => []
 | e::es' => chainBs (p-1) (L-e) (4*d-12-6*Z.of_N (LpN (p-1))) es'++Z.to_N (3*d-10)::frB (L-e) e
 end.
Fixpoint chainLf (L:nat) (es:list nat) : nat := match es with [] => L | e::es' => chainLf (L-e) es' end.
Fixpoint chainG (p:nat) (d:Z) (es:list nat) : N :=
 match es with [] => Z.to_N (-d) | _::es' => chainG (p-1) (4*d-12-6*Z.of_N (LpN (p-1))) es' end.
Fixpoint chainH (p:nat) (es:list nat) : list N := match es with [] => [] | _::es' => (6*LpF (p-1))%N::chainH (p-1) es' end.
Lemma LpN_odd n : exists v,Z.of_N (LpN (S n))=2*v+1.
Proof. exists (2*Z.of_N (LpN n)). rewrite lin3s7_blk.LpN_S. lia. Qed.
Lemma p4_pos n : 0<p4 n.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma next_mod p d : (2<=p)%nat -> d mod 4=2 -> (4*d-12-6*Z.of_N (LpN (p-1))) mod 4=2.
Proof.
 intros P D. destruct (LpN_odd (p-2)) as (v & Ev). replace (S (p-2)) with (p-1)%nat in Ev by lia.
 replace (4*d-12-6*Z.of_N (LpN (p-1))) with (2+(d-3*v-5)*4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma ev_of d : d mod 4=2 -> Z.even d=true.
Proof. intro D. apply Z.even_spec. exists (d/4*2+1). pose proof (Z.div_mod d 4 ltac:(lia)). lia. Qed.
Theorem chain_fall k es : forall p L d,(1<=L)%nat -> d mod 4=2 -> chainW k p L d es ->
 Fall L d (chainH p es) (chainBs p L d es) (chainLf L es) (chainG p d es) [].
Proof.
 induction es as [|e es IH];intros p L d L1 Dm W.
 - cbn [chainW chainH chainBs chainLf chainG] in W |- *. pose proof (p4_pos (P0K k)). apply F_stop;[exact L1|lia|lia].
 - cbn [chainW] in W. destruct W as (P2 & Le & Lp & (W1 & W2) & W3 & W4 & W5).
   cbn [chainH chainBs chainLf chainG].
   assert (He:Z.of_N (6*LpF (p-1))=6*Z.of_N (LpN (p-1))) by (rewrite N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
   replace L with ((L-e)+e)%nat at 1 by lia.
   apply F_step;[lia|exact W1|right;exact W2|exact (ev_of d Dm)|rewrite He;exact W3|].
   rewrite He. apply IH;[lia|exact (next_mod p d ltac:(lia) Dm)|exact W5].
Qed.
Lemma chain_H k es : forall p L d,chainW k p L d es -> chainH p es=firstn (length es) (dtsN p).
Proof.
 induction es as [|e es IH];intros p L d W;[reflexivity|].
 cbn [chainW] in W. destruct W as (P2 & _ & _ & _ & _ & _ & W5).
 destruct p as [|p];[lia|]. cbn [chainH length firstn dtsN]. replace (S p-1)%nat with p in * by lia. f_equal. exact (IH p _ _ W5).
Qed.
Lemma chain_len k es : forall p L d,chainW k p L d es -> es<>[] -> (length es+P0K k+1<=p)%nat.
Proof.
 induction es as [|e es IH];intros p L d W N;[congruence|].
 cbn [chainW] in W. destruct W as (P2 & _ & _ & _ & _ & _ & W5). cbn [length].
 destruct es as [|e2 es2];[cbn;lia|]. pose proof (IH _ _ _ W5 ltac:(discriminate)). lia.
Qed.
Lemma res2 z : 0<=z -> z mod 4=2 -> lin3e105_skel.rN (Z.to_N z)=2%nat.
Proof.
 intros Z0 Zm. unfold lin3e105_skel.rN. replace (Z.to_N z mod 4)%N with (Z.to_N (z mod 4)) by (rewrite Z2N.inj_mod by lia;reflexivity). rewrite Zm. reflexivity.
Qed.
Lemma frB_len L e : length (frB L e)=e.
Proof. unfold frB. rewrite length_map,length_seq. reflexivity. Qed.
Lemma frB_in L e b : In b (frB L e) -> exists i,(1<=i<=e)%nat /\ (b-2)%N=(6*LpF (L+i))%N.
Proof.
 unfold frB. intro H. apply in_map_iff in H. destruct H as (i & <- & H). apply in_seq in H. exists i. split;[lia|]. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Section Facts.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Lemma lp_p4 n : (n<PK k)%nat -> 3*Z.of_N (LpN n)+1<=p4 (PK k).
Proof. intro H. rewrite <-lin3e35_hcr.pow4_L,p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Theorem chain_facts es : forall p L d,(L<PK k)%nat -> (p<=PK k)%nat -> d mod 4=2 -> -64*p4 (PK k)<=d -> chainW k p L d es ->
 Forall (fun b=>broad k (b-2)%N) (chainBs p L d es) /\
 (length (chainBs p L d es)+chainLf L es=L+length es)%nat /\ (chainLf L es<=L)%nat /\
 (es<>[] -> (P0K k<chainLf L es)%nat /\ exists b0 bs,chainBs p L d es=b0::bs /\ lin3e105_skel.rN (b0-2)%N=2%nat) /\
 (p4 (P0K k)<=Z.of_N (chainG p d es)<=64*p4 (PK k)) /\ lin3e105_skel.rN (chainG p d es)=2%nat.
Proof.
 induction es as [|e es IH];intros p L d LP PP Dm Dl W.
 - cbn [chainW chainBs chainLf chainG length] in W |- *. pose proof (p4_pos (P0K k)). split;[constructor|]. split;[lia|]. split;[lia|]. split;[intro C;congruence|].
   split;[rewrite Z2N.id by lia;lia|]. apply res2;[lia|]. replace (-d) with (2+(-(d/4)-1)*4) by (pose proof (Z.div_mod d 4 ltac:(lia));lia).
   rewrite Z.mod_add by lia. reflexivity.
 - cbn [chainW] in W. destruct W as (P2 & Le & Lp & (W1 & W2) & W3 & W4 & W5).
   set (L':=(L-e)%nat) in *. set (d':=4*d-12-6*Z.of_N (LpN (p-1))) in *.
   pose proof (lin3e707_token.large_scale k ltac:(lia)) as (Big & X0 & X1).
   assert (L1:(1<=L')%nat) by lia.
   pose proof (lin3e108_end.UKg_gen L' L1) as Ug. pose proof (lp_p4 L' ltac:(lia)) as Lq.
   pose proof (lp_p4 (p-1) ltac:(lia)) as Lq2.
   assert (D':-64*p4 (PK k)<=d') by (unfold d';lia).
   destruct (IH (p-1)%nat L' d' ltac:(clear - Big L' LP P2 PP;lia) ltac:(clear - Big L' Lp P2 PP;lia) (next_mod p d ltac:(clear - Big P2;lia) Dm) D' W5) as (F & Ln & Lle & Ne & G & Gr).
   cbn [chainBs chainLf chainG]. fold L' d'.
   split;[|split;[|split;[|split;[|split]]]].
   + apply Forall_app. split;[exact F|]. constructor.
     * unfold broad. rewrite N2Z.inj_sub by lia. rewrite Z2N.id by lia. lia.
     * apply Forall_forall. intros b I.
       destruct (frB_in _ _ _ I) as (x & Hx & Eb). rewrite Eb. apply lin3e709_body.inner_gap. lia.
   + rewrite length_app. cbn [length]. rewrite frB_len. lia.
   + clear - Big L' Lle Lp;lia.
   + intros _. destruct es as [|e2 es2].
     * cbn [chainBs chainLf] in *. split;[unfold L';lia|]. exists (Z.to_N (3*d-10)),(frB L' e). split;[reflexivity|].
       replace (Z.to_N (3*d-10)-2)%N with (Z.to_N (3*d-12)) by lia. apply res2;[lia|].
       replace (3*d-12) with (2+(3*(d/4)-2)*4) by (pose proof (Z.div_mod d 4 ltac:(clear;lia));(clear - Big Dm L' Lp;lia)). rewrite Z.mod_add by lia. reflexivity.
     * destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb). split;[exact Lp2|].
       exists b0,(bs++Z.to_N (3*d-10)::frB L' e). split;[rewrite Eb;reflexivity|exact Rb].
   + exact G.
   + exact Gr.
Qed.
End Facts.
(* the interface of the m-step head: the head token t, its deficit, any Fall chain against the gaps Hs; the reading facts with the size length bs + Lf + 1 = PK + m *)
Definition fallOK k (m:nat) (t:Z) (b0:N) (bs:list N) (Lf:nat) (g:N) : Prop :=
 lin3xe0_trail.headOK k t (firstn (S m) (dtsN (PK k))) (b0::bs) Lf g /\
 Forall (broad k) ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)) /\ broad k (b0-2)%N /\ lin3e105_skel.rN (b0-2)%N=2%nat /\
 (1<=Lf)%nat /\ (S Lf<=PK k)%nat /\ (length bs+Lf+1=PK k+m)%nat /\
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k)) /\ lin3e105_skel.rN g=2%nat /\ (m<=P0K k)%nat.
(* the m-step window of the head token t = tokJ k i j: es = [e0; ...; em] (m = length of the tail), the first fall from PK-1 *)
Definition nestW k (e0:nat) (es:list nat) (t:Z) : Prop := chainW k (PK k) (PK k-1) (lin3xv3_lwin.dfOf k t) (e0::es).
Theorem nestW_fall k i j e0 es : (6<=k)%nat -> (2<=j)%nat -> expOK i j -> nestW k e0 es (tokJ k i j) ->
 exists b0 bs,chainBs (PK k) (PK k-1) (lin3xv3_lwin.dfOf k (tokJ k i j)) (e0::es)=b0::bs /\
  fallOK k (length es) (tokJ k i j) b0 bs (chainLf (PK k-1) (e0::es)) (chainG (PK k) (lin3xv3_lwin.dfOf k (tokJ k i j)) (e0::es)).
Proof.
 intros K7 J E W. set (t:=tokJ k i j) in *. set (df:=lin3xv3_lwin.dfOf k t) in *.
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 set (d:=(t-14)/3) in *.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr.
 pose proof (lin3e707_token.large_scale k ltac:(lia)) as (Big & X0 & X1).
 assert (P4b:3*Z.of_N (LpN (PK k))+1=4*p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 assert (L6:Z.of_N (L6K k)=6*Z.of_N (LpN (PK k))).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (lin3xe0_num.p4PK k K7) as Q. clear -Sx P4b Q. lia. }
 destruct (LpN_odd (PK k-1)) as (v & Ev). replace (S (PK k-1))%nat with (PK k) in Ev by (unfold PK;lia).
 assert (Dm:df mod 4=2).
 { unfold df,lin3xv3_lwin.dfOf. fold d. replace (4*d+12-Z.of_N (L6K k)) with (2+(d-3*v+1)*4) by lia. rewrite Z.mod_add by lia. reflexivity. }
 assert (W0:=W). unfold nestW in W0. cbn [chainW] in W0. fold df in W0.
 destruct W0 as (_ & Le & Lp & (W1 & W2) & _ & W4 & _).
 assert (Mo:UKg (PK k-1-e0)<=UKg (PK k-1)) by (replace (PK k-1)%nat with ((PK k-1-e0)+e0)%nat at 2 by lia;apply UKg_le;lia).
 pose proof (lin3e108_end.UKg_gen (PK k-1) ltac:(unfold PK;lia)) as Ug.
 pose proof (lp_p4 k K7 (PK k-1) ltac:(unfold PK;lia)) as Lq.
 assert (Kp:0<=Z.of_N (lin3e9_inv.kap (PK k-1))) by lia.
 assert (Df:df=4*d+12-Z.of_N (L6K k)) by reflexivity.
 destruct (chain_facts k K7 (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;(clear - Big;lia)) ltac:(clear;lia) Dm ltac:(clear - Big Dm Kp Lp Lq Mo Ug W2 W4 X0 df;lia) W) as (F & Ln & Lle & Ne & G & Gr).
 destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb).
 pose proof (chain_fall k (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;lia) Dm W) as Fl.
 rewrite (chain_H k (e0::es) (PK k) (PK k-1) df W) in Fl. rewrite Eb in Fl,F,Ln.
 pose proof (chain_len k (e0::es) (PK k) (PK k-1) df W ltac:(discriminate)) as Cl. cbn [length] in Cl.
 exists b0,bs. split;[exact Eb|]. split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
 - split;[unfold df in *;fold d;lia|]. split;[exact Fl|]. lia.
 - inversion F as [|x y Fb Fs]. subst.
   constructor;[unfold broad;rewrite Z2N.id by (clear - X0 W4 Df;lia);(clear - P4b L6 W2 W4 Mo Ug Lq Df;lia)|].
   apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & I). apply in_rev in I.
   exact (proj1 (Forall_forall _ _) Fs y I).
 - inversion F. assumption.
 - exact Rb.
 - lia.
 - lia.
 - cbn [length] in Ln. lia.
 - exact G.
 - exact Gr.
 - unfold PK in Cl. lia.
Qed.
(* The deterministic chain search: at each contact take the highest level L' = L-e (e = 0, 1, ...) whose window Kd L'+Tthr L' <= d <= UKg L' holds,
   pay, and stop when the new deficit is <= 0.  chainF = Some es gives the window (chainF_ok); chainF = None is a quantifier-free integer statement. *)
Fixpoint findE (k:nat) (d:Z) (L e n:nat) : option nat :=
 match n with
 | O => None
 | S n' => if andb (Kd (L-e)+Tthr (L-e) <=? d) (d <=? UKg (L-e)) then Some e else findE k d L (S e) n'
 end.
Fixpoint chainF (k f p L:nat) (d:Z) : option (list nat) :=
 match f with
 | O => None
 | S f' =>
   match findE k d L 0 (L-P0K k) with
   | None => None
   | Some e =>
     let L':=(L-e)%nat in let d':=4*d-12-6*Z.of_N (LpN (p-1)) in
     if andb (andb (Nat.leb (P0K k+2) p) (d'<=?UKg L')) (p4 (P0K k)+12<=?3*d) then
       (if d'<=?0 then (if p4 (P0K k)<=?-d' then Some [e] else None)
        else match chainF k f' (p-1) L' d' with Some es => Some (e::es) | None => None end)
     else None
   end
 end.
Lemma findE_ok k d L : forall n e r,findE k d L e n=Some r -> (e<=r)%nat /\ (r<e+n)%nat /\ Kd (L-r)+Tthr (L-r)<=d<=UKg (L-r).
Proof.
 induction n as [|n IH];intros e r F;cbn [findE] in F;[discriminate|].
 destruct (Kd (L-e)+Tthr (L-e) <=? d) eqn:A;destruct (d<=?UKg (L-e)) eqn:B;cbn [andb] in F.
 - injection F as <-. apply Z.leb_le in A,B. lia.
 - destruct (IH _ _ F). lia.
 - destruct (IH _ _ F). lia.
 - destruct (IH _ _ F). lia.
Qed.
Theorem chainF_ok k f : forall p L d es,chainF k f p L d=Some es -> chainW k p L d es.
Proof.
 induction f as [|f IH];intros p L d es F;cbn [chainF] in F;[discriminate|].
 destruct (findE k d L 0 (L-P0K k)) as [e|] eqn:Fe;[|discriminate].
 destruct (findE_ok k d L _ _ _ Fe) as (_ & Er & W1).
 destruct (Nat.leb (P0K k+2) p) eqn:P2;destruct (4*d-12-6*Z.of_N (LpN (p-1))<=?UKg (L-e)) eqn:W3;
  destruct (p4 (P0K k)+12<=?3*d) eqn:W4;cbn [andb] in F;try discriminate.
 apply Nat.leb_le in P2. apply Z.leb_le in W3,W4.
 destruct (4*d-12-6*Z.of_N (LpN (p-1))<=?0) eqn:D0.
 - destruct (p4 (P0K k)<=?-(4*d-12-6*Z.of_N (LpN (p-1)))) eqn:G;[|discriminate].
   injection F as <-. apply Z.leb_le in G. cbn [chainW]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact W1|]. split;[exact W3|]. split;[exact W4|exact G].
 - destruct (chainF k f (p-1) (L-e) (4*d-12-6*Z.of_N (LpN (p-1)))) as [es'|] eqn:R;[|discriminate].
   injection F as <-. cbn [chainW]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact W1|]. split;[exact W3|]. split;[exact W4|exact (IH _ _ _ _ R)].
Qed.
Lemma chainF_cons k f p L d es : chainF k f p L d=Some es -> exists e es',es=e::es'.
Proof.
 destruct f as [|f];cbn [chainF];[discriminate|]. destruct (findE k d L 0 (L-P0K k)) as [e|];[|discriminate].
 destruct (andb (andb _ _) _);[|discriminate]. destruct (_<=?0).
 - destruct (_<=?_);[|discriminate]. intro E. injection E as <-. eauto.
 - destruct (chainF k f _ _ _);[|discriminate]. intro E. injection E as <-. eauto.
Qed.
End lin3xw6_chain.

Module lin3xw6_site.
(* train A without its first n markers, then the word gap w and the older rows *)
Import lin3r_rules lin3b2_rle lin3e35_kap lin3e17_val lin3f01_enter.
Local Open Scope nat_scope.
Definition shortTrainN k (n w:nat) (O:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e20_den.trainRunsN (dtsN (PK k-n)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O).
Lemma dts_split n : forall p,n<=p -> dtsN p=firstn n (dtsN p)++dtsN (p-n).
Proof.
 induction n as [|n IH];intros p H;[cbn;rewrite Nat.sub_0_r;reflexivity|].
 destruct p as [|p];[lia|]. cbn [dtsN firstn app]. f_equal. replace (S p-S n) with (p-n) by lia. apply IH. lia.
Qed.
Lemma runs_app xs : forall ys Rr,lin3b2_rle.den (lin3e20_den.trainRunsN (xs++ys) Rr) 0inf=lin3e9_inv.trailR xs (lin3b2_rle.den (lin3e20_den.trainRunsN ys Rr) 0inf).
Proof. induction xs as [|x xs IH];intros ys Rr;[reflexivity|]. cbn [app lin3e20_den.trainRunsN lin3e9_inv.trailR]. rewrite <-IH. reflexivity. Qed.
Lemma train_firstN k n w O : n<=PK k ->
 lin3b2_rle.den (trainRuns (PK k) w O) 0inf=lin3e9_inv.trailR (firstn n (dtsN (PK k))) (lin3b2_rle.den (shortTrainN k n w O) 0inf).
Proof.
 intro H.
Local Transparent trainRuns.
unfold trainRuns,shortTrainN.
Local Opaque trainRuns.
rewrite (dts_split n (PK k) H) at 1. apply runs_app.
Qed.
End lin3xw6_site.

Module lin3xw6b_land.
(* The deficit chain lands below 75/16, at every level.
   With a = 2^pK k, Y = c 2^v, u = uK k and the head deficit df given by 45 df = 24 X + 150 - D (X = 16 a^4, D = DT a Y u of lin3xw6b_core),
   under 60/13 < a/Y < 75/16, 4 <= v, 1 <= c and pK k + 4k + 27 <= 3v, the deterministic search lin3xw6_chain.chainF returns Some.
   dseq: the deficits of the chain; closed: 45 (dseq m) = 24 4^(PK-m) + 150 - 4^m D (by induction on the pay);
   window_low: Kd n + Tthr n = 2 LpN n + 4; descent: below a level whose window misses d, the empty sliver (lin3xw6b_core.sliver) puts d in a lower window;
   land: by induction on the fuel, every step has 4m + v + 3 <= pK, |dseq m| >= a^3, and the last deficit is <= -a^3 <= -X0. *)
Import lin3k_phi lin3b1_jump lin3e35_kap lin3e83_law lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3xw6_chain lin3xw6b_core.
Lemma window_low n : (1<=n)%nat -> Kd n+Tthr n=2*Z.of_N (LpN n)+4.
Proof.
 intro N. rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen n N).
 unfold Tthr,lin3d14_kappa.e. pose proof (lin3z07_low.SW_kapG n N) as S. lia.
Qed.
Lemma four_L n : 3*Z.of_N (LpN n)+1=4^(Z.of_nat n+1).
Proof. rewrite <-lin3e35_hcr.pow4_L. f_equal. lia. Qed.
Lemma ukg_up n : (1<=n)%nat -> UKg n<=8*Z.of_N (LpN n).
Proof. intro N. rewrite (lin3e108_end.UKg_gen n N). lia. Qed.
Lemma findE_none k d L : forall n e,findE k d L e n=None -> forall x,(x<n)%nat -> ~(Kd (L-(e+x))+Tthr (L-(e+x))<=d<=UKg (L-(e+x))).
Proof.
 induction n as [|n IH];intros e F x X W;[lia|]. cbn [findE] in F.
 destruct (Kd (L-e)+Tthr (L-e) <=? d) eqn:A;destruct (d<=?UKg (L-e)) eqn:B;cbn [andb] in F;try discriminate.
 - destruct x as [|x];[apply Z.leb_nle in B;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(clear - X;lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
Qed.
Section Land.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Variables v c df : Z.
Notation P := (pK k).
Notation a := (2^pK k).
Notation u := (uK k).
Let Y := c*2^v.
Hypothesis V4 : 4<=v.
Hypothesis C1 : 1<=c.
Hypothesis Lo : 300*Y<65*a.
Hypothesis Hi : 16*a<75*Y.
Hypothesis V3 : P+4*Z.of_nat k+27<=3*v.
Let D := DT a Y u.
Hypothesis HD : 45*df=24*(16*(a*a*a*a))+150-D.
Lemma P_big : 579<=P.
Proof. pose proof (lin3v06_dates.pk_big k ltac:(lia)). lia. Qed.
Lemma v_le : v<=P.
Proof.
 destruct (Z.le_gt_cases v P) as [H|H];[exact H|exfalso].
 assert (2^P<2^v) by (apply Z.pow_lt_mono_r;lia). unfold Y in Lo.
 pose proof (mle 1 c (2^v) ltac:(apply Z.pow_nonneg;lia) C1). lia.
Qed.
Lemma u_le : 0<=u<=a.
Proof.
 unfold uK. split;[apply Z.pow_nonneg;lia|].
 change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). lia.
Qed.
Lemma PKz : Z.of_nat (PK k)=2*P+2.
Proof. unfold PK,pK. lia. Qed.
Fixpoint dseq (m:nat) : Z := match m with O => df | S m' => 4*dseq m'-12-6*Z.of_N (LpN (PK k-m'-1)) end.
Theorem closed m : (m<PK k)%nat -> 45*dseq m=24*4^(Z.of_nat (PK k-m))+150-4^(Z.of_nat m)*D.
Proof.
 induction m as [|m IH];intro M.
 - cbn [dseq]. rewrite HD. replace (PK k-0)%nat with (PK k) by lia. rewrite <-p4_eq,(lin3xe0_num.p4PK k K7). change (4^Z.of_nat 0) with 1. ring.
 - cbn [dseq]. pose proof (IH ltac:(lia)) as H. pose proof (four_L (PK k-m-1)) as F.
   replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in F by lia.
   replace (Z.of_nat (PK k-m)) with (Z.of_nat (PK k-S m)+1) in F,H by lia.
   rewrite Z.pow_add_r in F,H by (clear - M V4;lia). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. clear - D F H HD M V4;lia.
Qed.
Lemma QS m : (m<=PK k)%nat -> 4^(Z.of_nat m)*4^(Z.of_nat (PK k-m))=16*(a*a*a*a).
Proof.
 intro M. rewrite <-Z.pow_add_r by lia. replace (Z.of_nat m+Z.of_nat (PK k-m)) with (Z.of_nat (PK k)) by lia.
 rewrite <-p4_eq. exact (lin3xe0_num.p4PK k K7).
Qed.
Lemma Q2 m : 4^(Z.of_nat m)=2^(2*Z.of_nat m).
Proof. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. reflexivity. Qed.
Lemma step_facts m : (4*Z.of_nat m+v<=P+1) ->
 (0<dseq m -> 4*Z.of_nat m+v+3<=P) /\ (0<dseq m -> a*a*a<=dseq m) /\ (dseq m<=0 -> a*a*a<=-dseq m).
Proof.
 intro M. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 apply (core P v c u ltac:((clear - H; lia)) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) ltac:((clear; lia)) M (Q2 m) (QS m ltac:((clear - Mk; lia)))).
 exact (closed m Mk).
Qed.
Lemma pow2_lin x : 0<=x -> x<2^x.
Proof. intro H. apply Z.pow_gt_lin_r;lia. Qed.
Lemma sliver_at m n : 4*Z.of_nat m+v+3<=P -> (P0K k<n)%nat -> (n<=2*P0K k+1)%nat ->
 ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*dseq m<8*4^(Z.of_nat n+1)+10).
Proof.
 intros M N1 N2. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 apply (sliver P v c u ltac:(lia) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) (Z.of_nat n) (4^(Z.of_nat n+1)) ltac:(lia) M (Q2 m) (closed m Mk)).
 - exists (2^(2*Z.of_nat (PK k-m)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (pose proof PKz;(clear - H H0 H2 M Mk V4;lia)). f_equal. ring.
 - exists (2^(2*(Z.of_nat n+1)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. f_equal. ring.
 - lia.
 - (* Q (3840 u + 876) + 450 P + 810 < 2^v *)
   assert (E1:4^(Z.of_nat m)*(3840*u+876)<=2^(2*Z.of_nat m+2*Z.of_nat k+13)).
   { rewrite Q2. unfold uK. change 4 with (2^2). rewrite <-Z.pow_mul_r by (clear - K7;lia).
     rewrite !Z.pow_add_r by lia. change (2^13) with 8192.
     assert (1<=2^(2*Z.of_nat k)) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia).
     assert (0<2^(2*Z.of_nat m)) by (apply Z.pow_pos_nonneg;lia).
     pose proof (mle (3840*2^(2*Z.of_nat k)+876) (8192*2^(2*Z.of_nat k)) (2^(2*Z.of_nat m)) ltac:(clear - H3;lia) ltac:(clear - K7 V4;lia)). lia. }
   assert (E2:2^(2*Z.of_nat m+2*Z.of_nat k+13)<=2^(v-2)) by (apply Z.pow_le_mono_r;lia).
   assert (E3:450*P+810<=2^(v-2)).
   { pose proof (pow2_lin (v-13) ltac:(lia)) as L1. replace (v-2) with (11+(v-13)) by ring. rewrite Z.pow_add_r by (first [clear - H K7 V3 V4; lia | clear; lia | lia]). change (2^11) with 2048. lia. }
   assert (E4:2^v=2*2^(v-2)+2*2^(v-2)) by (replace v with (2+(v-2)) at 1 by ring;rewrite Z.pow_add_r by (first [clear - V4; lia | clear; lia | lia]);change (2^2) with 4;ring).
   assert (0<2^(v-2)) by (apply Z.pow_pos_nonneg;lia). clear - E1 E2 E3 E4 H V4;lia.
Qed.
(* below a window that misses d, the next window down holds d, or d is lower still *)
Lemma descent d L : (P0K k<L)%nat -> (L<=2*P0K k+1)%nat -> d<=UKg L -> 2*Z.of_N (LpN (S (P0K k)))+4<=d ->
 (forall n,(P0K k<n)%nat -> (n<=L)%nat -> ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*d<8*4^(Z.of_nat n+1)+10)) ->
 exists e,(e<L-P0K k)%nat /\ Kd (L-e)+Tthr (L-e)<=d<=UKg (L-e).
Proof.
 intros L1 L2 U Dlo SL.
 assert (C:forall e,(e<L-P0K k)%nat -> (exists x,(x<=e)%nat /\ Kd (L-x)+Tthr (L-x)<=d<=UKg (L-x)) \/ d<2*Z.of_N (LpN (L-e))+4).
 { induction e as [|e IH];intro E.
   - destruct (Z.le_gt_cases (2*Z.of_N (LpN L)+4) d) as [H|H].
     + left. exists 0%nat. split;[lia|]. replace (L-0)%nat with L by (clear - E V4;lia). rewrite (window_low L ltac:(lia)). lia.
     + right. replace (L-0)%nat with L by lia. exact H.
   - destruct (IH ltac:(clear - E;lia)) as [H|H];[left;destruct H as (x & X & W);exists x;split;[(clear - X;lia)|exact W]|].
     set (n:=(L-S e)%nat) in *.
     assert (En:(L-e)%nat=S n) by (unfold n;lia).
     rewrite En,lin3s7_blk.LpN_S in H.
     pose proof (SL n ltac:(unfold n;lia) ltac:(unfold n;lia)) as S0.
     pose proof (four_L n) as F.
     pose proof (lin3e108_l1b.UKg_lo n ltac:(unfold n;lia)) as Ul.
     assert (Hd:d<=8*Z.of_N (LpN n)-5*Z.of_nat n-2) by lia.
     destruct (Z.le_gt_cases (2*Z.of_N (LpN n)+4) d) as [H2|H2].
     + left. exists (S e). split;[lia|]. fold n. rewrite (window_low n ltac:(unfold n;(clear - E En F Hd L1 L2 V4 n;lia))). (clear - E En F H2 Hd L1 L2 S0 Ul V4 n; lia).
     + right. fold n. exact H2. }
 destruct (C (L-P0K k-1)%nat ltac:(lia)) as [(x & X & W)|H].
 - exists x. split;[lia|exact W].
 - exfalso. replace (L-(L-P0K k-1))%nat with (S (P0K k)) in H by lia. lia.
Qed.
Theorem land f : forall m L,4*Z.of_nat m+v+3<=P -> P<4*(Z.of_nat m+Z.of_nat f) -> (P0K k<L)%nat -> (L<=2*P0K k+1)%nat ->
 0<dseq m<=UKg L -> chainF k f (PK k-m) L (dseq m)<>None.
Proof.
 induction f as [|f IH];intros m L M Fm L1 L2 (D0 & DU).
 { exfalso. pose proof v_le. lia. }
 pose proof P_big as Pb. pose proof v_le as Vp.
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 assert (PK2:(PK k=2*P0K k+2)%nat) by reflexivity.
 destruct (step_facts m ltac:(lia)) as (_ & Mag & _). pose proof (Mag D0) as Dm.
 set (d:=dseq m) in *.
 assert (A2:a*a=p4 (P0K k)) by (symmetry;exact (lin3xe0_num.p4P0 k K7)).
 assert (Ab:1048576<=a) by exact (proj1 (lin3xe0_num.a_big k K7)).
 assert (A3:1048576*(a*a)<=a*a*a) by (pose proof (mle 1048576 a (a*a) ltac:(apply Z.mul_nonneg_nonneg;lia) Ab);lia).
 pose proof (four_L (S (P0K k))) as F1.
 assert (F1':4^(Z.of_nat (S (P0K k))+1)=16*(a*a)).
 { replace (Z.of_nat (S (P0K k))+1) with (2+Z.of_nat (P0K k)) by lia. rewrite Z.pow_add_r by (clear;lia). rewrite <-p4_eq,<-A2. reflexivity. }
 assert (Dlo:2*Z.of_N (LpN (S (P0K k)))+4<=d) by lia.
 destruct (descent d L L1 L2 DU Dlo (fun n N1 N2 => sliver_at m n M N1 ltac:(lia))) as (e & Er & W).
 cbn [chainF].
 destruct (findE k d L 0 (L-P0K k)) as [r|] eqn:Fe.
 2:{ exfalso. apply (findE_none k d L _ 0 Fe e Er). replace (0+e)%nat with e by lia. exact W. }
 destruct (findE_ok k d L _ _ _ Fe) as (_ & Rr & (W1 & W2)).
 set (L':=(L-r)%nat) in *.
 set (d':=4*d-12-6*Z.of_N (LpN (PK k-m-1))).
 assert (Ed':d'=dseq (S m)) by reflexivity.
 destruct (step_facts (S m) ltac:(lia)) as (Pos' & Mag' & Neg').
 rewrite <-Ed' in Pos',Mag',Neg'.
 assert (Wb:d'<=UKg L').
 { destruct (Z.le_gt_cases d' 0) as [H|H];[clear - W2 H;lia|].
   (* d' > 0: L' >= PK-m-2, and d' < 24/45 4^(PK-m-1) + 4 *)
   pose proof (closed (S m) ltac:(lia)) as Cl. rewrite <-Ed' in Cl.
   assert (Dp:0<D) by (apply (D_pos P v c u);try (first [clear - C1 H Hi L1 Lo PK2 Pb Pos' Pz Rr V4 Vp Y d'; lia | clear - Pb; lia | clear - V4; lia | clear - Vp; lia | clear - C1; lia | clear - H L1 Lo PK2 Pb Pos' Pz Rr V4 Y d'; lia | clear - H Hi L1 PK2 Pb Pos' Pz Rr V4 Y d'; lia | clear; lia | lia]);exact u_le).
   assert (0<4^(Z.of_nat (S m))) by (apply Z.pow_pos_nonneg;(clear;lia)).
   assert (Qd:0<4^(Z.of_nat (S m))*D) by (apply Z.mul_pos_pos;(clear - D Dp H0;lia)).
   pose proof (ukg_up L' ltac:(unfold L';(clear - H L1 PK2 Pb Pos' Pz Rr V4 d';lia))) as Uu.
   pose proof (four_L L') as FL.
   pose proof (four_L (PK k-m-1)) as Fp. replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in Fp by (clear - H L' L1 PK2 Pb Pos' Pz V4 d'; lia).
   assert (Lb:(PK k-m-2<=L')%nat).
   { destruct (Nat.le_gt_cases (PK k-m-2) L') as [X|X];[exact X|exfalso].
     assert (4^(Z.of_nat L'+1)*16<=4^(Z.of_nat (PK k-m))).
     { replace (Z.of_nat (PK k-m)) with ((Z.of_nat L'+1)+(Z.of_nat (PK k-m)-Z.of_nat L'-1)) by ring.
       rewrite (Z.pow_add_r 4 (Z.of_nat L'+1)) by (first [clear - H L' L1 PK2 Pb Pos' Pz V4 X d'; lia | clear - L'; lia | lia]). apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear;lia)|].
       change 16 with (4^2). apply Z.pow_le_mono_r;(first [clear - H L' L1 PK2 Pb Pos' Pz V4 X d'; lia | clear; lia | lia]). }
     unfold d' in H. (clear - Ab Cl D Dm FL Fp H H1 HD L' L1 Mag' Neg' Uu V4 W2 X d d'; lia). }
   pose proof (lin3e108_l1b.UKg_lo L' ltac:(unfold L';(clear - H L' L1 Lb PK2 Pb Pos' Pz V4 d'; lia))) as Ul2.
   assert (Lm:3*Z.of_N (LpN (PK k-m-2))+1<=3*Z.of_N (LpN L')+1) by (apply lin3xv3_lwin.LpN_le;exact Lb).
   pose proof (four_L (PK k-m-2)) as F2. replace (Z.of_nat (PK k-m-2)+1) with (Z.of_nat (PK k-S m)) in F2 by (clear - H L' L1 PK2 Pb Pos' Pz V4 d'; lia).
   assert (Lsmall:5*Z.of_nat L'+2<=4^(Z.of_nat (PK k-S m))).
   { set (x:=Z.of_nat (PK k-S m)) in *. pose proof (pow2_lin x ltac:((clear - H L' L1 PK2 Pb Pos' Pz V4 d' x; lia))).
     assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (first [clear - H L' L1 PK2 Pb Pos' Pz V4 d' x; lia | clear; lia | lia]);f_equal;ring).
     assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;(first [clear - V4 Pz PK2 Pos' H;lia | clear; lia | lia])).
     pose proof (mle 1024 (2^x) (2^x) ltac:(clear - H2 x;lia) ltac:(clear - H2 x;lia)). (clear - Ab Cl D E4 F2 H H1 H2 H3 HD L' L1 L2 Mag' PK2 Pos' Pz Qd V4 d d' x; lia). }
   (clear - Ab Cl D Dm F2 HD L' L1 Lm Lsmall Qd Ul2 V4 W2 d d'; lia). }
 assert (Dle:p4 (P0K k)+12<=3*d) by (clear - A2 A3 Ab Dm F1 F1' L1 Mag' Neg' V4 d d';lia).
 assert (B1:Nat.leb (P0K k+2) (PK k-m)=true) by (apply Nat.leb_le;(clear - Ab L1 M Mag' Neg' PK2 Pb Pos' Pz V4 d';lia)).
 assert (B2:(d'<=?UKg L')=true) by (apply Z.leb_le;exact Wb).
 assert (B3:(p4 (P0K k)+12<=?3*d)=true) by (apply Z.leb_le;exact Dle).
 fold L'. fold d'. rewrite B1,B2,B3. cbn [andb].
 destruct (d'<=?0) eqn:Z0.
 - apply Z.leb_le in Z0.
   assert (B4:(p4 (P0K k)<=?-d')=true) by (apply Z.leb_le;lia). rewrite B4. discriminate.
 - apply Z.leb_nle in Z0.
   replace (PK k-m-1)%nat with (PK k-S m)%nat by (clear - L1 PK2 Pb Pos' Pz V4 Z0 d';lia).
   pose proof (Pos' ltac:(lia)) as M'.
   assert (IHc:chainF k f (PK k-S m) L' (dseq (S m))<>None).
   { apply IH;[(clear - M' Z0 d'; lia)|(clear - Fm Z0 d'; lia)|unfold L';(clear - L1 Pb Pz Rr V4 Z0 d'; lia)|unfold L';(clear - L1 L2 Pb Pz V4 Z0 d'; lia)|split;[(clear - Ab Ed' L1 Mag' V4 Z0 d d'; lia)|rewrite <-Ed';exact Wb]]. }
   rewrite <-Ed' in IHc. destruct (chainF k f (PK k-S m) L' d');[discriminate|congruence].
Qed.
Theorem land_top : chainF k (PK k) (PK k) (PK k-1) df<>None.
Proof.
 pose proof P_big as Pb. pose proof v_le as Vp. pose proof u_le as Uu.
 destruct (step_facts 0 ltac:(lia)) as (Pos & Mag & Neg).
 assert (D0:0<dseq 0).
 { destruct (Z.le_gt_cases (dseq 0) 0) as [H|H];[|exact H]. exfalso.
   (* the head deficit is positive: 45 df = 384 a^4 + 150 - D and 300 Y < 65 a *)
   pose proof (Neg H) as N0. cbn [dseq] in N0.
   pose proof (low_bounds P v c u ltac:(lia) V4 Vp C1 Lo Hi Uu) as (L0 & L1).
   fold Y in L0,L1. unfold D,DT in HD.
   assert (E0:16<=65*a-300*Y).
   { pose proof (pow_split 2 v P ltac:(lia) Vp) as Ea.
     assert (Ee:65*a-300*Y=2^v*(65*2^(P-v)-300*c)) by (unfold Y;rewrite Ea at 1;ring).
     assert (16<=2^v) by (change 16 with (2^4);apply Z.pow_le_mono_r;lia).
     destruct (mul_ge_one (2^v) (65*2^(P-v)-300*c) ltac:(lia) ltac:(intro E;rewrite E in Ee;lia));lia. }
   assert (E1:16*(a*a*a)<=(65*a-300*Y)*(a*a*a)) by (apply mle;[apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];clear;lia|clear - E0;lia]).
   lia. }
 replace (PK k) with (PK k-0)%nat at 2 by lia.
 apply land;[lia|unfold PK,pK;lia|unfold PK;lia|unfold PK;lia|].
 split;[exact D0|].
 (* df <= UKg (PK-1) *)
 pose proof (closed 0 ltac:(unfold PK;lia)) as Cl. replace (PK k-0)%nat with (PK k) in Cl by lia.
 assert (Dp:0<D) by (apply (D_pos P v c u);try (clear - C1 Hi Lo Pb Uu V4 Vp Y;lia);exact Uu).
 change (4^Z.of_nat 0) with 1 in Cl.
 pose proof (lin3e108_l1b.UKg_lo (PK k-1) ltac:(unfold PK;lia)) as Ul.
 pose proof (four_L (PK k-1)) as F. replace (Z.of_nat (PK k-1)+1) with (Z.of_nat (PK k)) in F by (unfold PK;lia).
 assert (Ls:5*Z.of_nat (PK k-1)+2<=4^(Z.of_nat (PK k))).
 { set (x:=Z.of_nat (PK k)) in *. pose proof (pow2_lin x ltac:(lia)).
   assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - Pb V4 x;lia);f_equal;ring).
   assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;unfold x;pose proof PKz;lia).
   pose proof (mle 1024 (2^x) (2^x) ltac:(lia) ltac:(lia)). unfold x in *. lia. }
 lia.
Qed.
End Land.
End lin3xw6b_land.

Module lin3ya9_plan.
(* A late trail is an ordinary trail one pair further.
   tailLateO (lin3xe0_trail), the trail behind a late or nested head at pair h, is tailAtO (lin3h94_tail) at pair S h with the head token L6K and the late object in the rear.
   So every law about an ordinary trail with a free rear (the child's site and stop interface, lin3f02_last.tail_child) applies to it.  No register, no window. *)
Import lin3r_rules lin3e221_loop lin3e478_moves lin3e108_l1s lin3e36_res lin3e37_lean lin3xe0_trail lin3e137_cnt lin3e35_kap lin3e83_law lin3e134_fast
 lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
Lemma genR_step c p k : forall x a w acc,exists hd,genR c p x (S k) a w acc=hd::genR c p x k a w acc.
Proof.
 induction k as [|k IH];intros x a w acc;[eexists;reflexivity|].
 change (genR c p x (S (S k)) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) (S k) (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 change (genR c p x (S k) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) k (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 cbv zeta. apply IH.
Qed.
Lemma plan_tail ka y v : List.tl (plan ka y (S v))=plan ka y v.
Proof.
 unfold plan,endW. destruct (genR_step (cqK ka) (2*pK ka+2) (S v) (2*Z.of_nat ka+y) 0 1 [])%Z as (hd & E). rewrite E. reflexivity.
Qed.
Section Late.
Variables (o:bool) (n h a t:nat).
Local Notation m := (S n).
Local Notation k := (level n).
Hypothesis N : 2*S h+4<=cntA m o.
Hypothesis A4 : 4<=a.
Lemma turns_next : turnsLeftO o m h=S (turnsLeftO o m (S h)).
Proof using N. clear A4 a. destruct (turns_specO o m h ltac:(lia)) as (_ & L1). destruct (turns_specO o m (S h) N) as (_ & L2). lia. Qed.
Lemma late_objs : lateObjsO o n h a t=trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlanO o n (S h)).
Proof using N A4.
 unfold lateObjsO,finalPlanO. cbv zeta. rewrite turns_next. destruct (turns_specO o m (S h) N) as (U & _).
 destruct (turnsLeftO o m (S h)) as [|v];[lia|]. replace (S (S v)-1) with (S v) by lia. replace (S v-1) with v by lia. rewrite plan_tail.
 replace (i0K k+(a-2)+2) with (i0K k+(a+2-2)) by lia. reflexivity.
Qed.
Theorem late_ordinaryO l R dst : tailLateO o n l h a t R dst -> tailAtO o n l (S h) (a+2) t (L6K k) R dst.
Proof using N A4.
 unfold tailLateO,tailAtO. cbv zeta. rewrite late_objs,trlG_six. unfold finalPlanO. rewrite turns_next.
 replace (a+2*S (turnsLeftO o m (S h))) with (a+2+2*turnsLeftO o m (S h)) by lia. exact (fun H=>H).
Qed.
End Late.
End lin3ya9_plan.

Module lin3ya9_ltrail.
(* After the fall, the result is an ordinary trail one pair further,
   with head L6K and the late object in the rear, for either origin. *)
Import List lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e134_era
 lin3e368_origin lin3e134_tok lin3e134_pat lin3e134_end lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h94_tail lin3h94_fold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem finish_cross_fallO o Hs bs Lf g n l h a t R R2 c :
 let k:=level n in let i:=i0K k+(a-2) in
 6<=k -> 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*S h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xe0_trail.headOK k (tokJ k (i+2) (t+2)) Hs bs Lf g ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR Hs (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l (S h) (a+2) t (L6K k) (fallObjE k (tokJ k (i+2) (t+2)) bs Lf g [] R2) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL k t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlanO o n (S h))).
Proof.
 intros k i K7 A T X N E Y Cp Le ER Start.
 destruct (lin3xe0_trail.cross_fall o Hs bs Lf g n l h a t R R2 c K7 A T X ltac:(clear - N;lia) E Y Cp Le ER Start) as (dst & Run & End & Ser).
 exists dst. split;[exact Run|]. split;[exact (lin3ya9_plan.late_ordinaryO o n h a t N A l _ dst End)|]. split;[exact (lin3ya9_plan.turns_next o n h N)|].
 exact (eq_ind _ (seriesL k t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h)) Ser _ (lin3ya9_plan.late_objs o n h a t N A)).
Qed.
End lin3ya9_ltrail.
