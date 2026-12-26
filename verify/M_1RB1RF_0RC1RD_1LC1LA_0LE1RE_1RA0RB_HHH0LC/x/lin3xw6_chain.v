From L3 Require lin3xe0_num lin3s7_blk lin3e35_hcr lin3e108_l1b lin3e0_fastphi lin3w24_room lin3e108_end lin3e35_cst lin3d16_comp lin3e24_coord lin3xv8_fall lin3xv3_lwin lin3e707_token lin3e707_train lin3e709_body lin3xv3_lwalk lin3e105_skel lin3e24_law lin3e17_val lin3e216_room lin3e92_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3xv8_fall lin3e24_law lin3e17_val.
Local Notation LpF := lin3e0_fastphi.LpF.
(* lin3xw6_chain: THE m-STEP NESTED LATE WINDOW, NUMBERS AND THE FALL CHAIN, THE NESTING DEPTH A VARIABLE (the list es of fall lengths has m+1 entries).
   chainW k p L d es: a fresh climber of level L with deficit d in front of the train-A gaps 6 L_(p-1), 6 L_(p-2), ...
   step e::es': it falls e levels to L' = L-e (Kd L'+Tthr L' <= d <= UKg L', marker 3d-12 >= X0, L' > P0K), pays 4d-12 out of 6 L_(p-1)
   and stands with deficit d' = 4d - 12 - 6 L_(p-1) <= UKg L'; the last entry is followed by the closing gap -d' >= X0.
   chain_fall: the Fall chain of lin3xv8_fall; chain_facts: everything the reading needs (broad markers, residues, size length bs + Lf).
   headOK / fallOK: the interface used by the trail, site, walk, read and stop files of lin3xw6. *)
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
Section Facts.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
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
   assert (Kp:0<=Z.of_N (lin3e9_inv.kap L')) by lia.
   assert (D':-64*p4 (PK k)<=d') by (unfold d';lia).
   destruct (IH (p-1)%nat L' d' ltac:(lia) ltac:(lia) (next_mod p d ltac:(lia) Dm) D' W5) as (F & Ln & Lle & Ne & G & Gr).
   cbn [chainBs chainLf chainG]. fold L' d'.
   split;[|split;[|split;[|split;[|split]]]].
   + apply Forall_app. split;[exact F|]. constructor.
     * unfold broad. rewrite N2Z.inj_sub by lia. rewrite Z2N.id by lia. lia.
     * apply Forall_forall. intros b I.
       assert (I2:In ((b-2)%N) (lin3xv3_lwalk.midG L' e)) by (unfold lin3xv3_lwalk.midG;apply (in_map (fun b=>(b-2)%N));apply (proj1 (in_rev _ _));exact I).
       destruct (lin3xv3_lwalk.mid_in _ _ _ I2) as (x & Hx & Eb). rewrite Eb. apply lin3e709_body.inner_gap. lia.
   + rewrite length_app. cbn [length]. rewrite frB_len. lia.
   + lia.
   + intros _. destruct es as [|e2 es2].
     * cbn [chainBs chainLf] in *. split;[unfold L';lia|]. exists (Z.to_N (3*d-10)),(frB L' e). split;[reflexivity|].
       replace (Z.to_N (3*d-10)-2)%N with (Z.to_N (3*d-12)) by lia. apply res2;[lia|].
       replace (3*d-12) with (2+(3*(d/4)-2)*4) by (pose proof (Z.div_mod d 4 ltac:(lia));lia). rewrite Z.mod_add by lia. reflexivity.
     * destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb). split;[exact Lp2|].
       exists b0,(bs++Z.to_N (3*d-10)::frB L' e). split;[rewrite Eb;reflexivity|exact Rb].
   + exact G.
   + exact Gr.
Qed.
End Facts.
(* the interface of the m-step head: the head token t, its deficit, any Fall chain against the gaps Hs; the reading facts with the size length bs + Lf + 1 = PK + m *)
Definition headOK k (t:Z) (Hs bs:list N) (Lf:nat) (g:N) : Prop :=
 let df:=4*((t-14)/3)+12-Z.of_N (L6K k) in 0<=df<=UKg (PK k-1) /\ Fall (PK k-1) df Hs bs Lf g [] /\ 6*p4 (PK k)<t.
Definition fallOK k (m:nat) (t:Z) (b0:N) (bs:list N) (Lf:nat) (g:N) : Prop :=
 headOK k t (firstn (S m) (dtsN (PK k))) (b0::bs) Lf g /\
 Forall (broad k) ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)) /\ broad k (b0-2)%N /\ lin3e105_skel.rN (b0-2)%N=2%nat /\
 (1<=Lf)%nat /\ (S Lf<=PK k)%nat /\ (length bs+Lf+1=PK k+m)%nat /\
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k)) /\ lin3e105_skel.rN g=2%nat /\ (m<=P0K k)%nat.
(* the m-step window of the head token t = tokJ k i j: es = [e0; ...; em] (m = length of the tail), the first fall from PK-1 *)
Definition nestW k (e0:nat) (es:list nat) (t:Z) : Prop := chainW k (PK k) (PK k-1) (lin3xv3_lwin.dfOf k t) (e0::es).
Theorem nestW_fall k i j e0 es : (7<=k)%nat -> (2<=j)%nat -> expOK i j -> nestW k e0 es (tokJ k i j) ->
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
 destruct (chain_facts k K7 (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;lia) ltac:(lia) Dm ltac:(lia) W) as (F & Ln & Lle & Ne & G & Gr).
 destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb).
 pose proof (chain_fall k (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;lia) Dm W) as Fl.
 rewrite (chain_H k (e0::es) (PK k) (PK k-1) df W) in Fl. rewrite Eb in Fl,F,Ln.
 pose proof (chain_len k (e0::es) (PK k) (PK k-1) df W ltac:(discriminate)) as Cl. cbn [length] in Cl.
 exists b0,bs. split;[exact Eb|]. split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
 - split;[unfold df in *;fold d;lia|]. split;[exact Fl|]. lia.
 - inversion F as [|x y Fb Fs]. subst.
   constructor;[unfold broad;rewrite Z2N.id by lia;lia|].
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
(* THE DETERMINISTIC CHAIN SEARCH: at each contact take the highest level L' = L-e (e = 0, 1, ...) whose window Kd L'+Tthr L' <= d <= UKg L' holds,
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
