(* lin3ya6_lrows (stage lin3ya6): THE ROW TEST OF THE CHECKER WITH LEANING ROWS (lin3xv4_state.leanT beside lin3ya2_wstate.rowK), any level, the width an argument.
     estL     : the states of the rows; a row leans when lin3xv4_wlog.l_leanT says so on the table of logarithms (the kind written for it is not read);
     rowsLT   : every row passes, as a leaning row or by lin3ya2_wfast.rowK_fast (so this checker needs no second, fast form);
     rowsLT_sound : the facts of every row, and one walk through all the rows as a map;
     entryE, againE : the arrival for any list of states with row two not a tie, no bare row at 0 mod 4 from row four on, and a paid row over a bare one;
     stateL, stateLA : the tests of the two root classes; stateL_sound, stateLA_sound : rowsDirectL, rowsAgainL.  No level, no step bound. *)
From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test lin3xe2_num lin3xt0_tall lin3w48_c_w24_two lin3w24_tight lin3w35_second lin3e729_ready lin3e729_row lin3f57_third lin3f58_third lin3f59_rows lin3e648_initial lin3e763_facts lin3e668_law lin3e735_plain lin3e695_line lin3f61_toll lin3v18_second.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xe2_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation rkind := lin3xe2_num.rkind.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation linksAt := lin3xt0_tall.linksAt.
Local Notation tollN := lin3w48_c_w24_two.tollN.
From L3 Require lin3f27_fold lin3w12_guards lin3w01_tiesb lin3w01_ties lin3i12_rows lin3i12_fee lin3i41_prices lin3i43_slots lin3i49_form lin3v11_tie lin3v11_tierows.
From L3 Require Import lin3w48_pow lin3w11_mass.
From L3 Require lin3xe6_ap lin3w48_c_w18_two lin3xu0_row lin3xu0_walk lin3exv_edge lin3exv_dates lin3exv_num lin3xi2_num lin3xt0_num lin3w03_size lin3e771_retry.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
From L3 Require lin3xv4_visit lin3xv4_link lin3xv4_num lin3xb7_link lin3ya0_width lin3ya0_z_w48_fast lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_c_w12_level lin3xu0_kind.
From L3 Require Import lin3xu0_state lin3xv4_num.
Local Notation safeW := lin3ya0_z_w48_fast.safeE.
Local Notation zeroW := lin3ya0_z_w48_fast.zeroE.
Local Notation directW := lin3ya0_z_w48_fast.direct.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation run := lin3b2_rle.run.
From L3 Require lin3xt5_row lin3xv4_wlog lin3ya2_wbase lin3ya2_wtest lin3ya2_wfast lin3y03_num lin3ya2_wstate lin3ya6_prows lin3ya6_lean lin3ya6_lcover lin3ya6_gone lin3ya6_rows lin3ya6_three lin3xv4_state lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xu0_state lin3ya8_z_xu0_kind lin3ya8_z_xu0_level lin3xu0_level lin3xu0_arr lin3x05_guard lin3x05_shape lin3xe2_reg lin3xs4_parts lin3xs4_reg lin3w48_c_w12_level.
From L3 Require Import lin3r_rules lin3e221_loop lin3xu0_state lin3ya8_z_xu0_state lin3xu0_kind lin3ya8_z_xu0_kind lin3xv4_state lin3ya6_lean lin3ya6_lcover lin3xv6_link.
Local Notation ent := lin3w48_fast.ent.
Local Notation rowKW := lin3ya2_wstate.rowK.
Local Notation eF1 f := (lin3w48_c_w12_level.isF1 f).
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation walkZ := lin3ya8_z_xv4_link.walkB.
Definition rowsDirectL (n0 z:nat) : Prop := exists B,EntryBL n0 z B /\ forall f,lin3ya8_z_xv4_prod.RowsL n0 z f B.
Definition rowsAgainL (n0 z:nat) : Prop := exists B B1,EntryAgainL n0 z B B1 /\ lin3ya8_z_xv4_prod.RowsL n0 z FE B1.
Definition eflat (st:estate) : estate := match st with Reg s => Reg (flat s) | Lean => Lean end.
Definition eflats (us:list (Z*estate)) : list (Z*estate) := List.map (fun p=>(fst p,eflat (snd p))) us.
Lemma eflat_carry st : eCarry (eflat st)=eCarry st. Proof. destruct st as [s|];[destruct s;reflexivity|reflexivity]. Qed.
(* the arrival test on states *)
Definition arrE (vs:list (Z*estate)) : bool := match vs with
 | (_,s2)::(_,s3)::(_,s4)::us => (match s2 with Reg Tie => false | _ => true end && (if eCarry s2 then match s3 with Reg Paid | Reg Tall => true | _ => false end else true)
   && (if eCarry s3 then match s4 with Reg Paid | Reg Tall => true | _ => false end else true) && negb (eCarry s4) && List.forallb (fun p=>negb (eCarry (snd p))) us)%bool
 | _ => false end.
Lemma arr_eflats vs : arrE (eflats vs)=arrE vs.
Proof.
 destruct vs as [|[U2 s2] [|[U3 s3] [|[U4 s4] us]]];try reflexivity. unfold eflats. cbn [List.map fst snd arrE].
 replace (List.forallb (fun p=>negb (eCarry (snd p))) (List.map (fun p:Z*estate=>(fst p,eflat (snd p))) us)) with (List.forallb (fun p:Z*estate=>negb (eCarry (snd p))) us).
 - rewrite !eflat_carry. destruct s2 as [[]|],s3 as [[]|],s4 as [[]|];reflexivity.
 - induction us as [|[U s] us IH];[reflexivity|]. cbn [List.map List.forallb fst snd]. rewrite eflat_carry,IH. reflexivity.
Qed.
Lemma elast_flat vs : forall f,elast f (eflats vs)=elast f vs.
Proof. induction vs as [|[U st] vs IH];intro f;[reflexivity|]. unfold eflats in *. cbn [List.map elast fst snd]. rewrite IH. destruct st as [s|];[destruct s;reflexivity|reflexivity]. Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Section Fact1.
Variables (k j:nat).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Lemma lean_fact X U M : 7<=k -> j+4<=k -> pK k=X -> Z.of_nat (rM k j)=M -> leanT k (directW k X j) U M X=true -> LeanF k j /\ Z.of_nat (rU k j)=U /\ 9<=rU k j.
Proof.
 intros K J EX EM T. unfold leanT in T.
 do 6 (apply lin3xe2_num.both in T;let A:=fresh "A" in destruct T as (T & A)).
 rewrite ge_e in A2. rewrite le_e in A1. rewrite lin3ya0_z_w48_fast.safe_e in A3. rewrite lin3ya0_z_w48_fast.zero_e in A. apply Z.leb_le in A4. assert (Bz:(2*(16*Z.of_nat k+80)<=U)%Z) by (unfold bigT in T;apply Z.leb_le;exact T).
 pose proof (lin3xu0_row.row_is k j K J) as R. assert (Eu0:exists h,Z.of_nat (S h)=U) by (exists (Z.to_nat (U-1));lia). destruct Eu0 as (h & Eh).
 pose proof (half_le (S h)) as Hf. assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,Eh;reflexivity).
 pose proof (lin3ya0_z_w48_c_w11_tests.safe_test k j h (U-1)%Z X K EX ltac:(lia) A3) as S0.
 pose proof (ge_ok k j d r (S h) (S h/2) _ _ X 8 1 K R EX Eh E2 Hf ltac:(lia) ltac:(lia) A2) as Lo.
 pose proof (le_ok k j d r (S h) (S h/2) _ _ X 1066 100 K R EX Eh E2 Hf ltac:(lia) ltac:(lia) A1) as Hi.
 assert (Ev:S h mod 2=0 -> (867*4^Z.of_nat (dP d)<=100*valueAt d r (S h) (S h/2))%Z).
 { intro E. assert (Ez:Z.even U=true) by (apply Z.even_spec;exists (Z.of_nat (S h/2));pose proof (Nat.div_mod_eq (S h) 2);lia). rewrite Ez,ge_e in A0.
   exact (ge_ok k j d r (S h) (S h/2) _ _ X 867 100 K R EX Eh E2 Hf ltac:(lia) ltac:(lia) A0). }
 change (valueAt d r (S h) (S h/2)) with (rowPrice d r (S h)) in Lo,Hi,Ev.
 assert (X0:(0<4^Z.of_nat (dP d))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (Eu:rU k j=S h) by (exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j (rowPrice d r (S h)) K J ltac:(lia)))).
 rewrite <-Eu in Lo,Hi,Ev. assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;exact Eh).
 pose proof (row_wide k j d r (rM k j-1) K R ltac:(lia) (lin3ya0_z_w48_c_w11_tests.zero_test k j (rM k j-1) (M-1)%Z X K EX ltac:(lia) A)) as Mb.
 assert (F:LeanF k j) by (unfold LeanF;cbv zeta;split;[lia|split;[lia|split;[lia|split;[exact Hi|split;[exact Ev|exact Mb]]]]]).
 split;[exact F|]. split;[exact V|lia].
Qed.
End Fact1.
Notation logs := (list lin3xt5_row.lent) (only parsing).
Definition leanE (k:nat) (tb:logs) (X:Z) (j:nat) (U M:Z) (kd:rkind) : estate := if lin3xv4_wlog.l_leanT k (lin3ya2_wtest.getL k X tb j) U M X then Lean else Reg (kind0 U M kd).
Definition rowLT (k:nat) (tb:logs) (X:Z) (j:nat) (b:bool) (U M:Z) (kd:rkind) (st:estate) : bool := match st with Lean => if b then lin3ya2_wtest.l_zeroE (lin3ya2_wtest.getL k X tb j) M X else true | Reg _ => lin3ya2_wfast.rowK_fast k X tb j b U M kd end.
Fixpoint estL (k:nat) (X:Z) (tb:logs) (j:nat) (M:Z) (us:list (Z*rkind)) : list (Z*estate) := match us with nil => nil | (U,kd)::us' => (U,leanE k tb X j U M kd)::estL k X tb (S j) ((U-9)/4)%Z us' end.
Fixpoint rowsLT (k:nat) (X:Z) (tb:logs) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) (vs:list (Z*estate)) : bool := match us,vs with
 | nil,nil => true | (U,kd)::us',(_,st)::vs' => rowLT k tb X j b U M kd st &&& rowsLT k X tb (S j) (eCarry st) ((U-9)/4)%Z us' vs' | _,_ => false end.
Lemma estL_len k X tb us : forall j M,length (estL k X tb j M us)=length us.
Proof. induction us as [|[U kd] us IH];intros j M;[reflexivity|]. cbn [estL length]. rewrite IH. reflexivity. Qed.
Definition RowW (k j:nat) (b:bool) (U:Z) (st:estate) : Prop := forall f lo hi,(b=true -> f<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+erowG k j b st+4<=limit (dP (rD k j)) ->
 walkZ (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (enextS f U st,3) lo hi (erowG k j b st) 1 (erowB k j b st).
Theorem lean_row k j X U M (b:bool) : 7<=k -> j+4<=k -> pK k=X -> Z.of_nat (rM k j)=M -> LeanF k j -> Z.of_nat (rU k j)=U -> (if b then zeroW (directW k X j) M X else true)=true -> RowW k j b U Lean.
Proof.
 intros K J EX EM F V Rz f lo hi _ Lo Hi. cbn [erowG erowB enextS] in Hi|-*. rewrite <-(next_lean _ _ V). pose proof F as (Jm & _ & _ & _ & _ & Mb).
 refine (lin3ya8_z_xv4_link.lean_walk (rD k j) (rR k j) (rU k j) (lim k j b) (S j) (lean_date k j K J (lim k j b) F ltac:(unfold lim;destruct b;lia) _) _ f lo hi (proj1 (rok j)) (proj2 (rok j)) Lo Hi).
 apply (lim_pos k j b K J ltac:(lia) Mb). intros ->. rewrite lin3ya0_z_w48_fast.zero_e in Rz. exact (row_zero k j (rD k j) (rR k j) _ K (lin3xu0_row.row_is k j K J) (lin3ya0_z_w48_c_w11_tests.zero_test k j (rM k j) M X K EX EM Rz)).
Qed.
Theorem rowLT_sound m k j X U M (b:bool) kd : 7<=k -> j+4<=k -> pK k=X -> Z.of_nat (rM k j)=M -> (b=true -> raisedOK k j) -> rowLT k (lin3ya2_wbase.tabV k X m) X j b U M kd (leanE k (lin3ya2_wbase.tabV k X m) X j U M kd)=true ->
 exists st,eflat st=leanE k (lin3ya2_wbase.tabV k X m) X j U M kd /\ eFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ RowW k j b U st.
Proof.
 intros K J EX EM Rs T. pose proof (lin3ya2_wtest.rel_nth k X m j) as Rl. unfold leanE in *. destruct (lin3xv4_wlog.l_leanT k (lin3ya2_wtest.getL k X (lin3ya2_wbase.tabV k X m) j) U M X) eqn:L.
 - apply (lin3xv4_wlog.m_leanT k _ _ U M X Rl) in L. destruct (lean_fact k j X U M K J EX EM L) as (F & V & N). exists Lean. split;[reflexivity|]. split;[exact F|]. split;[exact V|]. split;[exact N|]. apply (lean_row k j X U M b K J EX EM F V). cbn [rowLT] in T. destruct b;[exact (lin3ya2_wtest.m_zeroE _ _ M X Rl T)|reflexivity].
 - cbn [rowLT] in T. rewrite lin3ya2_wfast.rowK_fast_eq in T. destruct (row_state _ _ _ _ _ _ _ (lin3ya6_prows.rowK_in _ _ _ _ _ _ _ T)) as (s & S0 & Ef).
   destruct (lin3ya8_z_xu0_state.row_sound k j X U M b K J EX EM Rs s S0) as (F & V & N & Lk). exists (Reg s). split;[cbn [eflat];rewrite Ef;reflexivity|]. split;[exact F|]. split;[exact V|]. split;[exact N|].
   intros f lo hi Nf Lo Hi. cbn [erowG erowB enextS] in Hi|-*. pose proof (rowV_size k j b s) as Sz.
   pose proof (lin3ya8_z_xv4_state.link_walk (10+Z.of_nat j)%Z (rowV k j b s) _ _ lo hi (Lk f Nf)) as W. cbv zeta in W. rewrite Sz in W. exact (W Lo Hi).
Qed.
(* rows after the first: the first row's walk is an argument, so that its deadline can be raised *)
Theorem rowsLT_sound k X m : let tb:=lin3ya2_wbase.tabV k X m in 7<=k -> pK k=X -> forall us j b M,j+length us+3<=k -> Z.of_nat (rM k j)=M -> (b=true -> raisedOK k j) -> rowsLT k X tb j b M us (estL k X tb j M us)=true ->
 exists vs,eflats vs=estL k X tb j M us /\ eFacts k j vs /\ forall b',(forall U st vs',vs=(U,st)::vs' -> RowW k j b' U st \/ b'=b) ->
  forall f lo hi,(b'=true -> f<>FV) -> Z.to_nat (10+Z.of_nat (j+length us)-536870912)+(liftP (length us) (dP (rD k j))+39)<=lo -> hi+erowsG k j b' vs+4<=limit (dP (rD k j)) ->
  walkZ (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (elast f vs,3) lo hi (erowsG k j b' vs) (length us) (erowsB k j b' vs).
Proof.
 intros tb K EX. induction us as [|[U kd] us IH];intros j b M Ln EM Rs T.
 - exists (@nil (Z*estate)). split;[reflexivity|]. split;[exact Logic.I|]. intros b' _ f lo hi _ _ _. exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _).
 - cbn [estL rowsLT length] in T,Ln. apply lin3xe2_num.both in T. destruct T as (T & Tr).
   destruct (rowLT_sound m k j X U M b kd K ltac:(lia) EX EM Rs T) as (st & Ef & F & V & N & W). fold tb in Ef. rewrite <-Ef,eflat_carry in Tr.
   assert (Dn:us=nil \/ us<>nil) by (destruct us;[left;reflexivity|right;discriminate]). destruct Dn as [->|Nn].
   + exists ((U,st)::nil). split;[unfold eflats;cbn [List.map fst snd estL];rewrite Ef;reflexivity|]. split;[exact (conj F (conj V (conj N Logic.I)))|].
     intros b' H f lo hi Nf Lo Hi. cbn [length erowsG erowsB elast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. destruct (H U st nil eq_refl) as [Q| ->];[apply Q|apply W];try assumption;lia.
   + assert (Ln':1<=length us) by (destruct us;[contradiction|cbn [length];lia]).
     assert (EM':Z.of_nat (rM k (S j))=((U-9)/4)%Z). { cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. rewrite Nat2Z.inj_div,Nat2Z.inj_sub by exact N. rewrite V. reflexivity. }
     assert (Rc:eCarry st=true -> raisedOK k (S j)) by (intro Q;destruct st as [s|];[|discriminate Q];destruct s;try discriminate Q;exact (carry_raises k j K ltac:(lia) F)).
     destruct (IH (S j) (eCarry st) _ ltac:(lia) EM' Rc Tr) as (vs & Es & Fs & Ws). exists ((U,st)::vs).
     split;[unfold eflats in *;cbn [List.map fst snd estL];rewrite Ef,Es;reflexivity|]. split;[exact (conj F (conj V (conj N Fs)))|].
     intros b' H f lo hi Nf Lo Hi. cbn [length erowsG erowsB elast] in *.
     assert (W0:RowW k j b' U st) by (destruct (H U st vs eq_refl) as [Q| ->];[exact Q|exact W]).
     assert (Nx:eCarry st=true -> enextS f U st<>FV) by (intro Q;destruct st as [s|];[|discriminate Q];destruct s;try discriminate Q;discriminate).
     pose proof (Ws (eCarry st) (fun _ _ _ _=>or_intror eq_refl) (enextS f U st)) as W1. rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
     pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (length us) (Pnx (dP (rD k j)))) as LL.
     change (liftP (S (length us)) (dP (rD k j))) with (liftP (length us) (Pnx (dP (rD k j)))) in Lo.
     change (S (length us)) with (1+length us). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (enextS f U st,3) _ lo (lo+2*length us) hi _ _ 1 _ _ _ eq_refl _ _).
     * apply W0;[exact Nf|lia|lia].
     * replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[exact Nx|replace (S j+length us) with (j+S (length us)) by lia;exact Lo|lia].
Qed.
End WidthS.
Section Lists.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma y7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma tall_as (P:estate->Prop) s : (match s with Reg Paid | Reg Tall => true | _ => false end)=true -> P (Reg Paid) -> P (Reg Tall) -> P s.
Proof. destruct s as [[]|];try discriminate;auto. Qed.
Theorem pass_E U3 s3 U4 s4 us : S (length us)=S z -> (if eCarry s3 then match s4 with Reg Paid | Reg Tall => true | _ => false end else true)=true -> eCarry s4=false -> List.forallb (fun p=>negb (eCarry (snd p))) us=true ->
 eFacts k 1 ((U3,s3)::(U4,s4)::us) -> lin3xv4_entry.PassL n0 z (erowsB k 1 false ((U3,s3)::(U4,s4)::us)).
Proof.
 intros Ln Cr N4 N Fs. destruct (eCarry s3) eqn:E.
 - destruct s3 as [s|];[|discriminate E]. destruct s;try discriminate E. cbn [eFacts eFact] in Fs. destruct Fs as (F3 & _ & _ & F4 & _ & _ & F5).
   assert (F4':Fact k 2 Paid) by (cbn [eCarry isCarry] in Cr;destruct s4 as [[]|];try discriminate Cr;exact F4).
   intros R c Start. destruct (pass_carryL n0 z Kz Z1 us ltac:(lia) N F3 F4' F5 R c Start) as (dst & Mv & Dn). exists dst. split;[exact Mv|].
   cbn [erowsB eCarry isCarry]. cbn [eCarry isCarry] in Cr. destruct s4 as [[]|];try discriminate Cr;exact Dn.
 - apply (lin3xv4_entry.pass_mixed n0 z Kz Z1 ((U4,s4)::us) U3 s3 Ln);[exact (andb_true_intro (conj (proj2 (Bool.negb_true_iff _) N4) N))|intros ->;discriminate E|exact Fs].
Qed.

Lemma beq_head s2 : (match s2 with Reg Tie => false | _ => true end)=true -> s2<>Reg Tie. Proof. intros H ->. discriminate H. Qed.
Theorem entryE vs : length vs=3+z -> arrE vs=true -> eFacts k 0 vs -> EntryBL n0 z (erowsB k 0 false vs).
Proof.
 intros Ln Ar Fs. destruct vs as [|[U2 s2] [|[U3 s3] [|[U4 s4] us]]];try discriminate Ar. cbn [length] in Ln. cbn [arrE] in Ar.
 apply andb_prop in Ar. destruct Ar as (Ar & N). apply andb_prop in Ar. destruct Ar as (Ar & N4). apply andb_prop in Ar. destruct Ar as (Ar & C3). apply andb_prop in Ar. destruct Ar as (T2 & C2).
 apply Bool.negb_true_iff in N4. destruct Fs as (F2 & _ & _ & Fs). pose proof (pass_E U3 s3 U4 s4 us ltac:(lia) C3 N4 N Fs) as Ps.
 assert (Dc:s2=Reg Carry \/ s2<>Reg Carry) by (destruct s2 as [[]|];[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity|right;discriminate]). destruct Dc as [->|Nc].
 - cbn [eCarry isCarry] in C2. cbn [eFacts] in Fs. destruct Fs as (F3 & _). assert (F3':Fact k 1 Paid) by (destruct s3 as [[]|];try discriminate C2;exact F3).
   assert (Q:EntryBL n0 z (fun X=>lin3f27_fold.rowsRuns [rowV k 0 false Carry] (lin3f27_fold.rowsRuns [rowV k 1 true Paid] (erowsB k 2 false ((U4,s4)::us) X)))).
   { apply (entry_carryL n0 z Kz Z1 _ F2 F3'). destruct s3 as [[]|];try discriminate C2;exact Ps. }
   destruct s3 as [[]|];try discriminate C2;exact Q.
 - assert (E:forall X,erowB k 0 false s2 (erowsB k 1 false ((U3,s3)::(U4,s4)::us) X)=erowsB k 0 false ((U2,s2)::(U3,s3)::(U4,s4)::us) X) by (intro X;destruct s2 as [[]|];try reflexivity;exfalso;exact (Nc eq_refl)).
   apply (ext_B n0 z _ _ E). destruct s2 as [s|].
   + cbn [erowB]. apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 s (fun H=>beq_head (Reg s) T2 (f_equal Reg H)) (fun H=>Nc (f_equal Reg H)) F2) Ps).
   + exact (entry_lean n0 z Kz Z1 _ F2 Ps).
Qed.
Theorem againE vs : C mod 4=3 -> length vs=3+z -> arrE vs=true -> eFacts k 0 vs -> EntryAgainL n0 z (erowsB k 0 false vs) (erowsB k 0 true vs).
Proof.
 intros M Ln Ar Fs. pose proof (entryE vs Ln Ar Fs) as En. apply (with_again n0 z _ _ En). intro X. pose proof (lin3x05_shape.root_big n z Kz) as BC. pose proof y7 as K.
 destruct vs as [|[U2 s2] [|[U3 s3] [|[U4 s4] us]]];try discriminate Ar. cbn [arrE] in Ar.
 apply andb_prop in Ar. destruct Ar as (Ar & _). apply andb_prop in Ar. destruct Ar as (Ar & _). apply andb_prop in Ar. destruct Ar as (Ar & _). apply andb_prop in Ar. destruct Ar as (T2 & _). destruct Fs as (F2 & _).
 assert (Dc:s2=Reg Carry \/ s2<>Reg Carry) by (destruct s2 as [[]|];[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity|right;discriminate]). destruct Dc as [->|Nc].
 - exact (carry_again n0 z Kz _ M F2).
 - assert (E:forall b,erowsB k 0 b ((U2,s2)::(U3,s3)::(U4,s4)::us) X=erowB k 0 b s2 (erowsB k 1 false ((U3,s3)::(U4,s4)::us) X)) by (intro b;destruct s2 as [[]|];try reflexivity;exfalso;exact (Nc eq_refl)). rewrite !E.
   destruct s2 as [s|].
   + pose proof (fun H=>beq_head (Reg s) T2 (f_equal Reg H)) as N1. pose proof (fun H=>Nc (f_equal Reg H)) as N2. cbn [erowB].
     exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 s N1 N2 F2) (lin3ya6_rows.raised_law n0 z Kz Z1 s M N1 N2 F2)).
   + exact (lean_again n0 z Kz Z1 _ F2).
Qed.
Lemma arr_low vs : arrE vs=true -> lin3xv4_prod.elow vs=true.
Proof.
 intro Ar. destruct vs as [|[U2 s2] [|[U3 s3] [|[U4 s4] us]]];try discriminate Ar. cbn [arrE] in Ar. apply andb_prop in Ar. destruct Ar as (Ar & N). apply andb_prop in Ar. destruct Ar as (_ & N4).
 unfold lin3xv4_prod.elow. cbn [List.skipn List.forallb snd]. rewrite N4,N. reflexivity.
Qed.
Lemma arr_free vs f g : arrE vs=true -> elast f vs=elast g vs.
Proof.
 intro Ar. destruct vs as [|[U2 s2] vs];[discriminate Ar|]. cbn [elast]. destruct s2 as [[]|];try reflexivity. destruct vs as [|[U3 s3] [|[U4 s4] us]];discriminate Ar.
Qed.
Theorem walk_rows vs b f : 2<=z -> length vs=3+z -> arrE vs=true -> eFacts k 0 vs -> elast FE vs=F1 ->
 (forall lo hi,Z.to_nat (10+Z.of_nat (0+(3+z))-536870912)+(liftP (3+z) (dP (rD k 0))+39)<=lo -> hi+erowsG k 0 b vs+4<=limit (dP (rD k 0)) ->
  walkZ (10+Z.of_nat 0)%Z (dP (rD k 0)) (f,3) (elast f vs,3) lo hi (erowsG k 0 b vs) (3+z) (erowsB k 0 b vs)) -> lin3ya8_z_xv4_prod.RowsL n0 z f (erowsB k 0 b vs).
Proof.
 intros Z2 Ln Ar Fs La W. pose proof y7 as K. rewrite (arr_free vs f FE Ar),La in W. exists (erowsG k 0 b vs),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (lin3xv4_prod.egrow n0 vs K 0 b Fs) as Gr. rewrite Ln in Gr. pose proof (lin3xv4_prod.ecosts_low n0 b vs (arr_low vs Ar)) as Co. pose proof (lin3ya8_z_xu0_level.sum_small n0 z Kz Z2) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
End Lists.
Section Tests.
Context {wdt:lin3ya0_width.Width}.
Definition lowE (st:estate) : bool := match st with Reg s => lin3ya6_gone.lowS s | Lean => false end.
Definition headE (us:list (Z*estate)) : bool := match us with (_,st)::_ => lowE st | nil => false end.
(* the two row tests: ag = the root is walked once more (C = 3 mod 4), then row two's deadline is one later *)
Definition stateL (ag:bool) (k z:nat) (F:Z) (t:lin3xs4_reg.ProdLevel) : bool := let X:=lin3y03_num.scaleT k in let us:=lin3ya6_prows.fillR z F t in let tb:=lin3ya2_wbase.tabV k X (3+z) in let vs:=estL k X tb 0 (F+1)%Z us in
 Nat.leb 2 z &&& arrE vs &&& eF1 (elast FE vs) &&& rowsLT k X tb 0 (ag && negb (headE vs))%bool (F+1)%Z us vs.
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Theorem stateL_facts ag F t : Z.of_nat (finalK k)=F -> (ag=true -> raisedOK k 0) -> stateL ag k z F t=true ->
 2<=z /\ exists vs,length vs=3+z /\ arrE vs=true /\ eFacts k 0 vs /\ forall f,(ag=true -> f<>FV) -> lin3ya8_z_xv4_prod.RowsL n0 z f (erowsB k 0 ag vs).
Proof.
 intros EF Rs H. unfold stateL in H. cbv zeta in H. set (us:=lin3ya6_prows.fillR z F t) in *. set (X:=lin3y03_num.scaleT k) in *. set (tb:=lin3ya2_wbase.tabV k X (3+z)) in *.
 do 3 (apply lin3xe2_num.both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.leb_le in H. split;[exact H|]. pose proof (y7 n0 z Kz) as K. pose proof (lin3y03_num.scale_ok k) as EX. fold X in EX.
 assert (Ln:length us=3+z) by (unfold us,lin3ya6_prows.fillR;apply lin3xe2_reg.fill_len).
 assert (EM:Z.of_nat (rM k 0)=(F+1)%Z) by (change (rM k 0) with (S (finalK k));lia).
 destruct (rowsLT_sound k X (3+z) K EX us 0 _ (F+1)%Z ltac:(lia) EM ltac:(intro Q;apply andb_prop in Q;exact (Rs (proj1 Q))) A) as (vs & Ef & Fs & W).
 cbv zeta in Ef,W. fold tb in Ef,W.
 assert (Lv:length vs=3+z) by (rewrite <-Ln,<-(estL_len k X tb us 0 (F+1)%Z),<-Ef;unfold eflats;rewrite List.map_length;reflexivity).
 assert (Ar:arrE vs=true) by (rewrite <-arr_eflats,Ef;exact A1). assert (La:elast FE vs=F1) by (rewrite <-elast_flat,Ef;unfold lin3w48_c_w12_level.isF1 in A0;destruct (elast FE _);[discriminate A0|reflexivity|discriminate A0]).
 exists vs. split;[exact Lv|]. split;[exact Ar|]. split;[exact Fs|]. intros f Nf. apply (walk_rows n0 z Kz ltac:(lia) vs ag f H Lv Ar Fs La). rewrite Ln in W. intros lo hi. apply W;[|exact Nf].
 intros U st vs' Ev. destruct (headE (estL k X tb 0 (F+1)%Z us)) eqn:Hd;[|right;rewrite Bool.andb_true_r;reflexivity]. destruct ag eqn:Eg;[left|right;reflexivity].
 rewrite <-Ef,Ev in Hd. cbn [eflats List.map fst snd headE] in Hd. rewrite Ev in Fs. destruct Fs as (F2 & V2 & _). destruct st as [s|];[|discriminate Hd].
 assert (Hl:lin3ya6_gone.lowS s=true) by (destruct s;try discriminate Hd;reflexivity). intros g lo0 hi0 Ng Lo Hi. cbn [erowG erowB enextS] in Hi|-*. pose proof (rowV_size k 0 true s) as Sz.
 pose proof (lin3ya6_gone.raise_low k 0 K ltac:(lia) s U g Hl F2 V2 (Rs eq_refl) (Ng eq_refl)) as L1.
 pose proof (lin3ya8_z_xv4_state.link_walk (10+Z.of_nat 0)%Z (rowV k 0 true s) _ _ lo0 hi0 L1) as Wk. cbv zeta in Wk. rewrite Sz in Wk. exact (Wk Lo Hi).
Qed.
Theorem stateL_sound F t : Z.of_nat (finalK k)=F -> stateL false k z F t=true -> rowsDirectL n0 z.
Proof.
 intros EF H. destruct (stateL_facts false F t EF ltac:(discriminate) H) as (Z2 & vs & Ln & Ar & Fs & W). exists (erowsB k 0 false vs).
 split;[exact (entryE n0 z Kz ltac:(lia) vs Ln Ar Fs)|]. intro f. exact (W f ltac:(discriminate)).
Qed.
Theorem stateLA_sound F t : Z.of_nat (finalK k)=F -> C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> stateL true k z F t=true -> rowsAgainL n0 z.
Proof.
 intros EF M X15 H. pose proof (y7 n0 z Kz) as K. pose proof (lin3ya6_gone.raised_two k K M ltac:(pose proof (lin3x05_shape.root_big n z Kz);lia) X15) as Rs.
 destruct (stateL_facts true F t EF (fun _=>Rs) H) as (Z2 & vs & Ln & Ar & Fs & W). exists (erowsB k 0 false vs),(erowsB k 0 true vs).
 split;[exact (againE n0 z Kz ltac:(lia) vs M Ln Ar Fs)|]. exact (W FE ltac:(discriminate)).
Qed.
End Level.
End Tests.
