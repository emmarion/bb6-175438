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
(* lin3xv4_state (stage lin3xv4, CLASS A): THE ROW STATES OF lin3xu0_state PLUS ONE, Lean: the row's date asks a price between 8 and 10.66 tops (at an even date from 8.67 tops).
   A leaned row is not a rowD (its train has another size), so a list of rows is read as a map of runs: erowB / erowsB, a link is lin3xv4_link.walkB.
   leanT    : the test of the new state, on the row's entry, any row index j
   Lean fact: LeanF k j;   sound_lean : test -> fact, date, walk with front leanNext (FV at dates 1, 2 mod 4; F1 at dates 3, 0)
   erows_sound : ANY list of old states and Lean, from any row j: facts and one walk through all the rows (the twin of lin3xu0_state.rows_sound) *)
Inductive estate := Reg (st:rstate) | Lean.
(* The tests: e is the row's entry at 1024 bits (the installed tests of lin3xu0_state), w the entry at the width of the class; a paid row may pass at either (paidW), a leaned row is tested at the class width. *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition LeanF k j : Prop := let d:=rD k j in let r:=rR k j in let x:=rU k j in let m:=rM k j in let y:=rowPrice d r x in let X:=(4^Z.of_nat (dP d))%Z in
 S x<m /\ 12<=x /\ (8*X<=y)%Z /\ (100*y<=1066*X)%Z /\ (x mod 2=0 -> (867*X<=100*y)%Z) /\ 0<wideMarker d r (m-1).
Definition leanT k (e:ent) (U M X:Z) : bool := bigT k U &&& (U+2<=?M)%Z &&& safeW e (U-1) X &&& geE e U (U/2) X 8 1 &&& leE e U (U/2) X 1066 100 &&& (if Z.even U then geE e U (U/2) X 867 100 else true) &&& zeroW e (M-1) X.
Definition paidW k (w:ent) (U M X:Z) (st:rstate) : bool := match st with Paid => bigT k U &&& lin3ya0_z_w48_fast.cutE w U M X | _ => false end.
Definition eFact k j (st:estate) : Prop := match st with Reg s => Fact k j s | Lean => LeanF k j end.
Definition erowB k j (b:bool) (st:estate) (T:list run) : list run := match st with
 | Reg s => rowsRuns [rowV k j b s] T | Lean => lin3xv4_visit.leanRow (rD k j) (rR k j) (rU k j) (lim k j b) T end.
Definition erowG k j (b:bool) (st:estate) : nat := match st with Reg s => rowsGrow [rowV k j b s] | Lean => rowGrow (rD k j) (rR k j) (rU k j) (lim k j b) end.
Definition erowS k (e w:ent) (X:Z) (b:bool) (U M:Z) (st:estate) : bool := match st with Reg s => if paidW k w U M X s then true else rowS k e X b U M s | Lean => (if b then zeroW w M X else true) &&& leanT k w U M X end.
Definition leanNext (U:Z) : lin3f27_link.front := if ((U mod 4=?1)%Z || (U mod 4=?2)%Z)%bool then FV else F1.
Definition enextS (f:lin3f27_link.front) (U:Z) (st:estate) : lin3f27_link.front := match st with Reg s => nextS f U s | Lean => leanNext U end.
Definition eCarry (st:estate) : bool := match st with Reg s => isCarry s | Lean => false end.
Lemma next_lean x U : Z.of_nat x=U -> lin3xv4_link.leanFront x=leanNext U.
Proof.
 intros <-. unfold lin3xv4_link.leanFront,leanNext. replace (Z.of_nat x mod 4)%Z with (Z.of_nat (x mod 4)) by (rewrite Nat2Z.inj_mod;reflexivity). pose proof (Nat.mod_upper_bound x 4 ltac:(lia)).
 destruct (x mod 4) as [|[|[|[|a]]]];try reflexivity. exfalso;lia.
Qed.
(* ---- walks compose; an old link is a walk *)
Lemma lift_add n1 : forall n2 P,liftP n2 (liftP n1 P)=liftP (n1+n2) P.
Proof. induction n1 as [|a IH];intros n2 P;[reflexivity|]. exact (IH n2 (Pnx P)). Qed.
Theorem walk_app mg P f f1 f2 lo lo1 hi g1 g2 n1 n2 B1 B2 : lo1=lo+2*n2 -> walkB mg P f f1 lo1 hi g1 n1 B1 -> walkB (mg+Z.of_nat n1)%Z (liftP n1 P) f1 f2 lo (hi+g1) g2 n2 B2 ->
 walkB mg P f f2 lo hi (g1+g2) (n1+n2) (fun T=>B1 (B2 T)).
Proof.
 intros -> W1 W2 q s Q H. destruct (W1 q s ltac:(lia) H) as (o1 & l1 & e1 & q1 & R1 & M1 & A1 & A2 & D1).
 destruct (W2 q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & R2 & M2 & C1 & C2 & D2).
 do 3 eexists. exists q2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|].
 split;[rewrite <-lift_add;replace (mg+Z.of_nat (n1+n2))%Z with (mg+Z.of_nat n1+Z.of_nat n2)%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem link_walk mg (w:lin3f27_fold.rowD) f f' lo hi : let P:=let '(d,_,_,_,_):=w in dP d in linkAt mg w f f' -> Pnx P+39<=lo -> hi+rowsGrow [w]+4<=limit P ->
 walkB mg P f f' lo hi (rowsGrow [w]) 1 (rowsRuns [w]).
Proof.
 destruct w as [[[[d r] u] m] v]. intros P L Lo Hi. subst P. cbn [lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in *.
 pose proof (L f' lo hi [] ltac:(cbn [length];lia) Hi (lin3xb7_link.link_rows _ _ _ _ _ [] Logic.I)) as K.
 intros q s Q H. destruct (K q s Q H) as (o & l & e & q' & R & M & A1 & A2 & _ & D). exists o,l,e,q'.
 split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[cbn [lin3f27_fold.rowsGrow] in A2;rewrite Nat.add_0_r in A2;exact A2|exact D].
Qed.
Lemma walk_none mg P f lo hi : walkB mg P f f lo hi 0 0 (fun T=>T).
Proof.
 intros q s Q H. pose proof (lin3xb7_link.link_rows mg P f lo hi [] Logic.I q s ltac:(cbn [length];lia) H) as (o & l & e & q' & R & M & A1 & A2 & _ & D).
 exists o,l,e,q'. split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|exact D].
Qed.
(* ---- the new state *)
Section Sound.
Variables (k j:nat) (X U M:Z) (b:bool).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis Kb : (Z.of_nat k<=1000000)%Z.
Hypothesis EX : pK k=X.
Hypothesis EM : Z.of_nat (rM k j)=M.
Hypothesis Rs : b=true -> raisedOK k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation e := (direct k X j).
Local Notation w := (directW k X j).
Theorem lean_date m : LeanF k j -> rM k j<=m -> 0<wideMarker d r (m-1) -> lin3xv4_link.leanDate d r (rU k j) m (S j).
Proof.
 intros (Jm & Bg & Lo & Hi & Ev & Last) Lm Lm1. pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (proj1 Rg) as Rs0.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:(0<4^Z.of_nat (dP d))%Z) by (apply Z.pow_pos_nonneg;lia).
 unfold lin3xv4_link.leanDate. cbv zeta.
 split;[exact Rg|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[exact Hi|]. split;[exact Ev|]. split;[exact Lm1|].
 split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)).
Qed.
Theorem sound_paidW st : paidW k w U M X st=true -> Sound k j U b st.
Proof.
 destruct st;try discriminate. cbn [paidW]. intro T. apply lin3xe2_num.both in T. destruct T as (B & P). rewrite lin3ya0_z_w48_fast.cut_e in P. pose proof (lin3ya0_z_w48_c_w12_level.cutT_low _ _ _ _ _ P) as Lo.
 pose proof (lin3xu0_row.row_is k j K J) as R.
 destruct (lin3ya0_z_w48_c_w12_level.cut_facts k j (Z.to_nat U) (rM k j) U M X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & Jm).
 pose proof (row_paid k j d r (S h) K R H1) as Pd.
 assert (Eu:rU k j=S h) by (exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_toll k j _ K J Pd))).
 assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;lia). pose proof (lin3xe2_num.big_up _ _ _ V B) as Bg.
 rewrite <-Eh,<-(eq_trans Eu (eq_sym Eh)) in Pd. assert (Jl:rU k j<rM k j) by (rewrite Eu;lia).
 destruct (lin3w48_c_w12_level.cut_marks k j d r (rU k j) (rM k j) h K R Eu H2 H3 Zr ltac:(lia) Jl) as (Ma & Mb).
 split;[exact (conj Jl Pd)|]. split;[exact V|]. split;[lia|]. intros fr Nf. destruct (lin3w48_c_w12_level.slot_at _ _ V ltac:(lia)) as (Sl & Es).
 pose proof (lin3xu0_row.row_clear k j (rU k j) K J Bg) as Cl. unfold rowV,lim,nextS. cbv zeta. destruct b.
 - destruct (Rs eq_refl) as [Sv|Gn].
   + apply lin3xt0_tall.free_link. apply (lin3xu0_walk.cut_row k j (S (rM k j)) K J Jl ltac:(lia) Pd Cl _ _ Sl Es _ _ Ma);[|exact (rok0 k j K J Kb)|exact (rok1 k j K J Kb)].
     replace (S (rM k j)-1) with (rM k j) by lia. exact (saved_pos k j (rM k j) K J ltac:(lia) Sv).
   + exact (lin3xu0_walk.gone_row k j K J Jl (rM k j) _ _ _ fr Jl Pd Cl Sl Es Ma Mb Gn (Nf eq_refl) (rok0 k j K J Kb) (rok1 k j K J Kb)).
 - apply lin3xt0_tall.free_link. exact (lin3xu0_walk.cut_row k j (rM k j) K J Jl Jl Pd Cl _ _ Sl Es _ _ Ma Mb (rok0 k j K J Kb) (rok1 k j K J Kb)).
Qed.
Theorem sound_lean : erowS k e w X b U M Lean=true -> LeanF k j /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\
 forall fr lo hi,Pnx (dP d)+39<=lo -> hi+erowG k j b Lean+4<=limit (dP d) -> walkB (10+Z.of_nat j)%Z (dP d) (fr,3) (leanNext U,3) lo hi (erowG k j b Lean) 1 (erowB k j b Lean).
Proof.
 cbn [erowS]. intro T. apply lin3xe2_num.both in T. destruct T as (Rz & T). unfold leanT in T.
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
 split;[exact F|]. split;[exact V|]. split;[lia|]. intros fr lo hi L0 H0. cbn [erowG erowB] in *. rewrite <-(next_lean _ _ V).
 refine (lin3xv4_link.lean_walk d r (rU k j) (lim k j b) (S j) (lean_date (lim k j b) F ltac:(unfold lim;destruct b;lia) _) _ fr lo hi (rok0 k j K J Kb) (rok1 k j K J Kb) L0 H0).
 apply (lim_pos k j b K J ltac:(lia) Mb). intros ->. rewrite lin3ya0_z_w48_fast.zero_e in Rz. exact (row_zero k j d r _ K R (lin3ya0_z_w48_c_w11_tests.zero_test k j (rM k j) M X K EX EM Rz)).
Qed.
End Sound.
(* ---- ANY LIST *)
Fixpoint erowsS k (X:Z) (tb tw:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*estate)) : bool := match us with
 | nil => true | (U,st)::us' => erowS k (tb j) (tw j) X b U M st &&& erowsS k X tb tw (S j) (eCarry st) ((U-9)/4)%Z us' end.
Fixpoint elast (f:lin3f27_link.front) (us:list (Z*estate)) : lin3f27_link.front := match us with nil => f | (U,st)::us' => elast (enextS f U st) us' end.
Fixpoint erowsB k (j:nat) (b:bool) (us:list (Z*estate)) (T:list run) : list run := match us with nil => T | (_,st)::us' => erowB k j b st (erowsB k (S j) (eCarry st) us' T) end.
Fixpoint erowsG k (j:nat) (b:bool) (us:list (Z*estate)) : nat := match us with nil => 0 | (_,st)::us' => erowG k j b st+erowsG k (S j) (eCarry st) us' end.
Fixpoint eFacts k (j:nat) (us:list (Z*estate)) : Prop := match us with nil => True | (U,st)::us' => eFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ eFacts k (S j) us' end.
Theorem erow_sound k j X U M b st : 7<=k -> j+4<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> Z.of_nat (rM k j)=M -> (b=true -> raisedOK k j) -> erowS k (direct k X j) (directW k X j) X b U M st=true ->
 eFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\
 forall fr lo hi,(b=true -> fr<>FV) -> Pnx (dP (rD k j))+39<=lo -> hi+erowG k j b st+4<=limit (dP (rD k j)) -> walkB (10+Z.of_nat j)%Z (dP (rD k j)) (fr,3) (enextS fr U st,3) lo hi (erowG k j b st) 1 (erowB k j b st).
Proof.
 intros K J Kb EX EM Rs T. destruct st as [s|].
 - assert (Sd:Sound k j U b s) by (cbn [erowS] in T;destruct (paidW _ _ _ _ _ _) eqn:Pw;[exact (sound_paidW k j X U M b K J Kb EX EM Rs s Pw)|exact (row_sound k j X U M b K J Kb EX EM Rs s T)]).
   destruct Sd as (F & V & N & Lk). split;[exact F|]. split;[exact V|]. split;[exact N|].
   intros fr lo hi Nf Lo Hi. cbn [erowG erowB enextS] in *. pose proof (link_walk _ (rowV k j b s) (fr,3) (nextS fr U s,3) lo hi (Lk fr Nf)) as W. cbv zeta in W. rewrite rowV_size in W. exact (W Lo Hi).
 - destruct (sound_lean k j X U M b K J Kb EX EM Rs T) as (F & V & N & W). split;[exact F|]. split;[exact V|]. split;[exact N|]. intros fr lo hi _ Lo Hi. exact (W fr lo hi Lo Hi).
Qed.
Theorem erows_sound k X tb tw : 7<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (forall j,tb j=direct k X j) -> (forall j,tw j=directW k X j) ->
 forall us j b M f,j+length us+3<=k -> Z.of_nat (rM k j)=M -> (b=true -> raisedOK k j) -> (b=true -> f<>FV) -> erowsS k X tb tw j b M us=true ->
 eFacts k j us /\ forall lo hi,liftP (length us) (dP (rD k j))+39<=lo -> hi+erowsG k j b us+4<=limit (dP (rD k j)) ->
  walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (elast f us,3) lo hi (erowsG k j b us) (length us) (erowsB k j b us).
Proof.
 intros K Kb EX Tb Tw. induction us as [|[U st] us IH];intros j b M f Ln EM Rs Nf T;[split;[exact Logic.I|intros lo hi _ _;exact (walk_none _ _ _ _ _)]|].
 cbn [erowsS length] in T,Ln. apply lin3xe2_num.both in T. destruct T as (T & Tr). rewrite Tb,Tw in T.
 destruct (erow_sound k j X U M b st K ltac:(lia) Kb EX EM Rs T) as (F & V & N & W).
 assert (Rc:us<>nil -> eCarry st=true -> raisedOK k (S j) /\ enextS f U st<>FV).
 { intros Nn C. destruct us as [|u0 us];[contradiction|]. cbn [length] in Ln. destruct st as [s|];[|discriminate C]. destruct s;try discriminate C. split;[exact (carry_raises k j K ltac:(lia) F)|discriminate]. }
 assert (G:eFacts k (S j) us /\ (us<>nil -> forall lo hi,liftP (length us) (dP (rD k (S j)))+39<=lo -> hi+erowsG k (S j) (eCarry st) us+4<=limit (dP (rD k (S j))) ->
  walkB (10+Z.of_nat (S j))%Z (dP (rD k (S j))) (enextS f U st,3) (elast (enextS f U st) us,3) lo hi (erowsG k (S j) (eCarry st) us) (length us) (erowsB k (S j) (eCarry st) us))).
 { destruct us as [|u0 us];[split;[exact Logic.I|intro C;contradiction C;reflexivity]|]. cbn [length] in Ln.
   assert (EM':Z.of_nat (rM k (S j))=((U-9)/4)%Z). { cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. rewrite Nat2Z.inj_div,Nat2Z.inj_sub by exact N. rewrite V. reflexivity. }
   destruct (IH (S j) (eCarry st) _ (enextS f U st) ltac:(cbn [length];lia) EM' (fun C=>proj1 (Rc ltac:(discriminate) C)) (fun C=>proj2 (Rc ltac:(discriminate) C)) Tr) as (Fs & Ws).
   split;[exact Fs|intros _;exact Ws]. }
 destruct G as (Fs & Ws). split;[exact (conj F (conj V (conj N Fs)))|]. intros lo hi Lo Hi. cbn [erowsG erowsB elast length] in *.
 destruct us as [|u0 us].
 - cbn [erowsG erowsB elast length lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. exact (W f lo hi Nf Lo Hi).
 - specialize (Ws ltac:(discriminate)). cbn [length] in Ln. rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in Ws.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (length (u0::us)) (Pnx (dP (rD k j)))) as LL.
   change (S (length (u0::us))) with (1+length (u0::us)). refine (walk_app _ _ _ (enextS f U st,3) _ lo (lo+2*length (u0::us)) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply W;[exact Nf|change (liftP (S (length (u0::us))) (dP (rD k j))) with (liftP (length (u0::us)) (Pnx (dP (rD k j)))) in Lo;lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply Ws;[exact Lo|lia].
Qed.
(* the old lists are lists here *)
Definition regs (us:list (Z*rstate)) : list (Z*estate) := List.map (fun p=>(fst p,Reg (snd p))) us.
Theorem regs_keep k X tb tw us : forall j b M,rowsS k X tb j b M us=true -> erowsS k X tb tw j b M (regs us)=true.
Proof.
 induction us as [|[U st] us IH];intros j b M T;[reflexivity|]. cbn [regs List.map fst snd erowsS rowsS erowS eCarry] in T|-*. fold (regs us). apply lin3xe2_num.both in T. destruct T as (T & Tr).
 rewrite T,(IH _ _ _ Tr). match goal with |- (if ?c then _ else _) &&& _=_ => case c end;reflexivity.
Qed.
Theorem regs_facts k us : forall j,eFacts k j (regs us) -> Facts k j us.
Proof. induction us as [|[U st] us IH];intros j F;[exact Logic.I|]. cbn [regs List.map fst snd eFacts Facts eFact] in F|-*. fold (regs us) in F. destruct F as (A & B & C & F). exact (conj A (conj B (conj C (IH _ F)))). Qed.
(* the table kinds (lin3xu0_kind) with the wide paid test *)
Definition rowKW k (e w:ent) (X:Z) (b:bool) (U M:Z) (kd:rkind) : bool := if paidW k w U M X (lin3xu0_kind.kind0 U M kd) then true else lin3xu0_kind.rowK k e X b U M kd.
Fixpoint rowsKW k (X:Z) (tb tw:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowKW k (tb j) (tw j) X b U M kd &&& rowsKW k X tb tw (S j) (isCarry (lin3xu0_kind.kind0 U M kd)) ((U-9)/4)%Z us' end.
Theorem rowsKW_states k X tb tw us : forall j b M,rowsKW k X tb tw j b M us=true -> exists vs,erowsS k X tb tw j b M (regs vs)=true /\ lin3xu0_kind.flats vs=lin3xu0_kind.statesK M us.
Proof.
 induction us as [|[U kd] us IH];intros j b M H;[exists (@nil (Z*rstate));split;reflexivity|]. cbn [rowsKW] in H. apply lin3xe2_num.both in H. destruct H as (A & B).
 assert (Q:exists st,erowS k (tb j) (tw j) X b U M (Reg st)=true /\ lin3xu0_kind.flat st=lin3xu0_kind.kind0 U M kd).
 { unfold rowKW in A. destruct (paidW _ _ _ _ _ _) eqn:Pw.
   - exists (lin3xu0_kind.kind0 U M kd). split;[cbn [erowS];rewrite Pw;reflexivity|]. destruct (lin3xu0_kind.kind0 U M kd);try discriminate Pw;reflexivity.
   - destruct (lin3xu0_kind.row_state _ _ _ _ _ _ _ A) as (st & S0 & E). exists st. split;[|exact E]. cbn [erowS]. rewrite S0. match goal with |- (if ?c then _ else _)=_ => case c end;reflexivity. }
 destruct Q as (st & S0 & E). destruct (IH _ _ _ B) as (vs & S1 & E1). exists ((U,st)::vs). split.
 - cbn [regs List.map fst snd erowsS eCarry]. fold (regs vs). rewrite <-E,lin3xu0_kind.flat_carry in S1. rewrite S0. exact S1.
 - unfold lin3xu0_kind.flats in *. cbn [List.map fst snd lin3xu0_kind.statesK]. rewrite E,E1. reflexivity.
Qed.
Theorem regs_runs k us : forall j b T,erowsB k j b (regs us) T=rowsRuns (rowsV k j b us) T.
Proof.
 induction us as [|[U st] us IH];intros j b T;[reflexivity|]. cbn [regs List.map fst snd erowsB rowsV]. fold (regs us). rewrite IH.
 change (rowV k j b st::rowsV k (S j) (isCarry st) us) with ([rowV k j b st]++rowsV k (S j) (isCarry st) us). rewrite lin3f34_rows.rowsRuns_app. reflexivity.
Qed.
End WidthS.
