(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62.
From L3 Require Import d0_to_e12_ret d40_to_r20_jumpc e12_to_e17_bval e12_to_e40_clsx e17_to_f74_low e22_aend_to_aend e27_to_e28_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e503_mass.
Import lin3b1_jump lin3s7_blk Znumtheory lin3e17_abs lin3e17_val lin3e0_fastphi lin3e22_aend.
Local Open Scope N_scope.
Lemma absorbed_size p : (1<=p)%nat -> forall q T w G v g,
 (2<=q)%nat -> absF q T w G (dtsN p)=Some (v,g) -> length v=(q+p)%nat.
Proof.
 induction p as [|m IH];[lia|]. intros _ q T w G v g H.
 cbn [dtsN absF]. destruct (_ && _)%bool;[|discriminate].
 destruct (landF _ _) as [z|] eqn:E;[|discriminate].
 destruct m.
 - cbn [dtsN absF]. intro A. injection A as <- _.
   pose proof (proj1 (proj2 (Land_props _ _ _ H (landF_ok _ _ _ H E)))). lia.
 - intro A. pose proof (IH ltac:(lia) (S q) _ _ _ _ _ ltac:(lia) A). lia.
Qed.
Lemma last_fund m : (3<=m)%nat ->
 62+3*N.of_nat (S (S m)+S m)<=6*LpN m.
Proof.
 intro H. induction m as [|m IH];[lia|].
 destruct (Nat.eq_dec m 2) as [->|N];[vm_compute;discriminate|].
 specialize (IH ltac:(lia)). rewrite LpN_S. lia.
Qed.
Theorem enough_cells p w T n G v g :
 (4<=p)%nat -> absF (S p) T w G (dtsN p)=Some (v,g) ->
 62<=n+cellsW w+absQ G (dtsN p)-cellsW v.
Proof.
 intros P E. pose proof (absorbed_size p ltac:(lia) (S p) _ _ _ _ _ ltac:(lia) E) as L.
 pose proof (cellsW_le3 v) as C. rewrite L in C.
 destruct p as [|[|m]];try lia.
 pose proof (last_fund (S m) ltac:(lia)) as A.
 cbn [dtsN absQ]. rewrite LpF_eq. lia.
Qed.
End lin3e503_mass.

Module lin3e503_price.
Import lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk Znumtheory lin3e15_cross.
Local Open Scope N_scope.
Definition part (y:N) i := y / 4^N.of_nat i mod 4.
Definition delta (l d:N) : Z :=
 ((3-Z.of_N d)*Z.of_N l - (if (2<=?d)%N then 1 else 0))%Z.
Fixpoint funds (y:N) (b:nat) (s:Z) (k:nat) : Z :=
 match k with
 | O => s
 | S i => (funds y b s i + delta (LpN (b+i)) (part y (S (b+i))))%Z
 end.
Definition solvent y b s k := forall i, (i<=k)%nat -> (0<=funds y b s i)%Z.
Fixpoint above_base (y:N) (b k:nat) : list ps :=
 match k with
 | O => []
 | S i => pairOf (part y (S (b+i))) :: above_base y b i
 end.
Lemma base_split y b k :
 lowW y (b+k)=above_base y b k ++ lowW y b.
Proof.
 induction k as [|i IH];[rewrite Nat.add_0_r;reflexivity|].
 rewrite Nat.add_succ_r. cbn [lowW above_base app]. rewrite IH. reflexivity.
Qed.
Lemma room_step y b s i :
 solvent y b s (S i) <-> solvent y b s i /\
 (0<=funds y b s i + delta (LpN (b+i)) (part y (S (b+i))))%Z.
Proof.
 split.
 - intro H. split;[intros j J;apply H;lia|exact (H (S i) (le_n _))].
 - intros [H F] j J. destruct (Nat.eq_dec j (S i)) as [->|D];[exact F|apply H;lia].
Qed.
Definition agrees y b s k (o:option (N*N)) :=
 match o with
 | None => ~solvent y b s k
 | Some (l,v) => solvent y b s k /\ l=LpN (b+k) /\ Z.of_N v=funds y b s k
 end.
Lemma one_charge y b s k o :
 agrees y b s k o ->
 agrees y b s (S k) (okG1 (pairOf (part y (S (b+k)))) o).
Proof.
 destruct o as [[l v]|].
 2:{ intros H G. exact (H (proj1 (proj1 (room_step _ _ _ _) G))). }
 intros (H & -> & V).
 pose proof (room_step y b s k) as C. cbn [funds] in C.
 pose proof (LpN_pos (b+k)) as P.
 assert (B:part y (S (b+k))<4) by (unfold part;apply N.mod_lt;lia).
 unfold agrees. cbn [funds]. rewrite Nat.add_succ_r,LpN_S.
 remember (part y (S (b+k))) as d.
 assert (D:d=0 \/ d=1 \/ d=2 \/ d=3) by lia.
 destruct D as [->|[->|[-> | ->]]];cbn [pairOf N.eqb Pos.eqb okG1 delta N.leb N.compare Pos.compare] in *.
 all: try change (delta (LpN (b+k)) 0) with (3*Z.of_N (LpN (b+k))-0)%Z in *.
 all: try change (delta (LpN (b+k)) 1) with (2*Z.of_N (LpN (b+k))-0)%Z in *.
 all: try change (delta (LpN (b+k)) 2) with (1*Z.of_N (LpN (b+k))-1)%Z in *.
 all: try change (delta (LpN (b+k)) 3) with (0*Z.of_N (LpN (b+k))-1)%Z in *.
 all: try (split;[apply C;split;[exact H|lia]|split;lia]).
 destruct (N.leb_spec 1 v);[split;[apply C;split;[exact H|lia]|split;lia]|].
 intro F. apply C in F. lia.
Qed.
Lemma full_pass y b s k w :
 okGS w=Some (LpN b,s) ->
 agrees y b (Z.of_N s) k (okGS (above_base y b k++w)).
Proof.
 intro E. induction k as [|k IH].
 - cbn [above_base app]. rewrite E. split.
   + intros i H. replace i with 0%nat by lia. cbn [funds]. lia.
   + rewrite Nat.add_0_r. auto.
 - exact (one_charge _ _ _ _ _ IH).
Qed.
Lemma enough_iff y b s k w :
 okGS w=Some (LpN b,s) ->
 (isS (okGS (above_base y b k++w))=true <-> solvent y b (Z.of_N s) k).
Proof.
 intro H. pose proof (full_pass y b s k w H) as A.
 clear H. destruct (okGS (above_base y b k++w)) as [[l v]|];cbn [isS agrees] in *.
 - split;[intro;exact (proj1 A)|reflexivity].
 - split;[discriminate|intro F;exact (False_rect _ (A F))].
Qed.
Lemma ordinary y b k w : okS w=okGS w ->
 okS (above_base y b k++w)=okGS (above_base y b k++w).
Proof.
 intro H. induction k as [|i IH];[exact H|].
 cbn [above_base app okS okGS]. rewrite IH.
 unfold pairOf. repeat destruct (_ =? _); destruct (okGS _) as [[l v]|];reflexivity.
Qed.
End lin3e503_price.

Module lin3e503_abs.
Import lin3k_phi lin3r20_round lin3r20_jumpc lin3s7_blk Znumtheory lin3e15_cross lin3e17_abs lin3e503_price.
Local Open Scope N_scope.
Definition inside P (T:Z) :=
 (0<=T)%Z /\ Z.to_N T mod 4=0 /\ Z.to_N T<4^N.of_nat (S P).
Definition normal P T := inside P T /\ solvent (Z.to_N T) 0 0 P.
Definition alternate P T :=
 let U:=(T+4)%Z in inside P U /\ Z.to_N U mod 64=32 /\ solvent (Z.to_N U) 2 8 (P-2).
Lemma inside_test P T : tchk P T=true <-> inside P T.
Proof. unfold tchk,inside. rewrite !andb_true_iff,Z.leb_le,N.eqb_eq,N.ltb_lt. tauto. Qed.
Lemma normal_test P T :
 (tchk P T && isS (okGS (lowW (Z.to_N T) P))=true <-> normal P T).
Proof.
 unfold normal. rewrite andb_true_iff,inside_test.
 replace (lowW (Z.to_N T) P) with (above_base (Z.to_N T) 0 P++[]) by (symmetry;apply (base_split _ 0 P)).
 rewrite (enough_iff _ 0 0 P [] eq_refl). reflexivity.
Qed.
Lemma last_two y : y mod 4=0 -> (lowW y 2=[pB;pD] <-> y mod 64=32).
Proof.
 intro F. split.
 - intro H. pose proof (Tv_lowW y 2) as T. rewrite H,F,N.add_0_r in T. exact (eq_sym T).
 - intro H. rewrite lowW_mod. change (4^N.of_nat 3) with 64. rewrite H. reflexivity.
Qed.
Lemma low_two y : exists a b, lowW y 2=[a;b].
Proof. eexists. eexists. reflexivity. Qed.
Lemma alt_test P T : (2<=P)%nat ->
 let u:=lowW (Z.to_N (T+4)) P in
 (tchk P (T+4) && isDb (lastP u) && isBb (lastP (removelast u)) &&
    isS (okGS (removelast (removelast u)++[pB;pDp]))=true <-> alternate P T).
Proof.
 intros H u. unfold alternate,u. rewrite !andb_true_iff,inside_test.
 set (y:=Z.to_N (T+4)). destruct (low_two y) as (a & b & E).
 replace (lowW y P) with (lowW y (2+(P-2))) by (f_equal;lia).
 rewrite base_split,E. set (v:=above_base y 2 (P-2)).
 replace (v++[a;b]) with ((v++[a])++[b]) by (rewrite <-app_assoc;reflexivity).
 rewrite !lastP_app,!removelast_last,lastP_app.
 unfold v. rewrite (enough_iff _ 2 8 _ [pB;pDp] eq_refl).
 assert (D:isDb b=true /\ isBb a=true <-> [a;b]=[pB;pD]).
 { destruct a,b;cbn;intuition congruence. }
 split.
 - intros (((A & B) & C) & F). split;[exact A|]. split;[|exact F].
   apply (proj1 (last_two y (proj1 (proj2 A)))). rewrite E. apply D. auto.
 - intros (A & B & F). apply (proj2 (last_two y (proj1 (proj2 A)))) in B.
   rewrite E in B. apply D in B. tauto.
Qed.
Theorem absorb_exact P T : (2<=P)%nat ->
 ((exists w,landF P T=Some w) <-> normal P T \/ alternate P T).
Proof.
 intro H. rewrite <-(normal_test P T),<-(alt_test P T H). cbv zeta.
 unfold landF. rewrite !lowW_fast. cbv zeta.
 destruct (_ && _)%bool;[split;[auto|intro;eexists;reflexivity]|].
 destruct (_ && _)%bool;[split;[auto|intro;eexists;reflexivity]|].
 split;[intros [w E]|intros [E|E]];discriminate.
Qed.
End lin3e503_abs.

Module lin3e503_end.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit Znumtheory lin3e15_cross lin3e503_price lin3e15_psi lin3e17_ddj lin3e17_bval lin3e22_climb.
Local Open Scope N_scope.
Lemma frozen_guard v : NF v ->
 (isS (okGS (v++[pDp]))=true <->
  solvent (Z.to_N (Ev (v++[pDp])+4)) 1 4 (length v)).
Proof.
 intro F. assert (V:Ev (v++[pDp])=(Z.of_N (Tv (v++[pD]))-4)%Z).
 { unfold Ev. rewrite (fex_app _ _ F),(nfrz_Dp _ F),!Tv_app.
   change (fex [pDp]) with 0. change (Tv [pDp]) with 0. change (Tv [pD]) with 0.
   cbn [length]. lia. }
 rewrite V,Z.sub_add,N2Z.id. set (y:=Tv (v++[pD])).
 assert (E:above_base y 1 (length v)=v).
 { pose proof (base_split y 1 (length v)) as A.
   replace (1+length v)%nat with (length (v++[pD])) in A by (rewrite length_app;cbn;lia).
   unfold y in A at 1. assert (D:NF [pD]) by repeat constructor. rewrite (lowW_Tv _ (proj2 (NF_app v [pD]) (conj F D))) in A.
   assert (B:lowW y 1=[pD]) by (apply (lowW_eq 1 v [pD]);[repeat constructor|reflexivity]).
   rewrite B in A. symmetry. exact (app_inv_tail _ _ _ A). }
 rewrite <-(enough_iff y 1 4 _ [pDp] eq_refl),E. reflexivity.
Qed.
Definition end_value P hb (T:Z) :=
 (2048*4^Z.of_nat (P-1)*(Z.of_nat (hdd hb)+1)+16-32*(4*T-8))%Z.
Theorem terminal_guard u P hb T :
 NF u -> (length u+2=P)%nat -> Z.of_N (Tv (u++[pB;pD]))=T ->
 (isS (okGS (wEof hb u))=true <-> solvent (Z.to_N (end_value P hb T)) 1 4 (P+3)).
Proof.
 intros F L <-.
 pose proof (Ev_wE hb u F) as V.
 rewrite (Ev_app u _ F) in V. change (Ev [pB;pDp;pB]) with 120%Z in V.
 change (4^Z.of_nat (length [pB;pDp;pB]))%Z with 64%Z in V.
 assert (X:end_value P hb (Z.of_N (Tv (u++[pB;pD])))=(Ev (wEof hb u)+4)%Z).
 { unfold end_value. rewrite Tv_app.
   replace (P-1)%nat with (S (length u)) by lia.
   change (4^N.of_nat (length [pB;pD])) with 16.
   change (Tv [pB;pD]) with 32. lia. }
 rewrite X.
 set (v:=shp (hdd hb) u++[mkp (lastlo (hdd hb) u) 0;pD;pC;pD;pC]).
 assert (E:wEof hb u=v++[pDp]) by (unfold v,wEof;rewrite <-app_assoc;reflexivity).
 assert (M:length v=(P+3)%nat) by (unfold v;rewrite length_app,shp_length;cbn;lia).
 rewrite E,<-M. apply frozen_guard. unfold v. apply NF_app. split;[apply shp_NF|].
 destruct (lastlo (hdd hb) u);repeat constructor.
Qed.
End lin3e503_end.

Module lin3e503_last.
Import lin3k_phi lin3r20_jumpc lin3s7_blk Znumtheory lin3e15_cross lin3e17_abs lin3e503_price lin3e17_valb lin3e17_ddj lin3e503_abs lin3e28_merge
 lin3e503_end.
Local Open Scope N_scope.
Definition finished hb w :=
 exists u, splitB w=Some u /\ isS (okGS (wEof hb u))=true.
Definition last_number P hb T :=
 normal P T /\ Z.to_N T mod 64=32 /\
 solvent (Z.to_N (end_value P hb T)) 1 4 (P+3).
Lemma direct_end hb v a b :
 NF v -> nfz b=true -> (finished hb (v++[a;pinc b;pB]) <->
 a=pB /\ b=pD /\ isS (okGS (wEof hb v))=true).
Proof.
 intros F FB. split.
 - intros (u & U & E). apply splitB_ok in U as [H _].
   apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H. cbn [rev app] in H.
   injection H as B A G.
   apply (f_equal (@rev ps)) in G. rewrite !rev_involutive in G.
   subst u. split;[exact A|]. split;[destruct b;try discriminate;reflexivity|exact E].
 - intros (-> & -> & G). exists v. exact (conj (splitB_app _ F) G).
Qed.
Lemma no_alt_end hb v : ~ finished hb (v++[pC;pB;pB]).
Proof.
 intros (u & U & _). apply splitB_ok in U as [H _].
 apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H. discriminate.
Qed.
Theorem last_exact P hb T : (2<=P)%nat ->
 ((exists w, landF P T=Some w /\ finished hb w) <-> last_number P hb T).
Proof.
 intro H. unfold last_number. rewrite <-(normal_test P T).
 unfold landF. rewrite !lowW_fast. cbv zeta.
 destruct (tchk P T && isS (okGS (lowW (Z.to_N T) P)))%bool eqn:C.
 2:{ match goal with |- (exists _,(if ?b then _ else _)=_ /\ _) <-> _ => destruct b end;split;try (intros [D _];discriminate).
     - intros (w & A & B). injection A as <-. exact (False_rect _ (no_alt_end _ _ B)).
     - intros (w & A & B). discriminate. }
 apply andb_true_iff in C as [K _].
 pose proof (tchk_Tv _ _ K) as V. apply inside_test in K as (_ & F & _).
 set (y:=Z.to_N T) in *. set (v:=above_base y 2 (P-2)).
 destruct (low_two y) as (a & b & E).
 assert (A:lowW y P=v++[a;b]).
 { unfold v. rewrite <-E,<-base_split. f_equal. lia. }
 pose proof (NF_lowW y P) as N0. pose proof (lowW_length y P) as L.
 rewrite A in N0,L,V |- *. apply NF_app in N0 as [D DN]. assert (FB:nfz b=true) by (exact (Forall_inv (Forall_inv_tail DN))). rewrite length_app in L.
 replace (v++[a;b]) with ((v++[a])++[b]) by (rewrite <-app_assoc;reflexivity).
 rewrite removelast_last,lastP_app,<-app_assoc. cbn [app].
 rewrite <-(last_two _ F),E.
 split.
 - intros (w & B & G). injection B as <-.
   apply (proj1 (direct_end _ _ _ _ D FB)) in G as (-> & -> & R).
   split;[reflexivity|]. split;[reflexivity|]. exact (proj1 (terminal_guard v P hb T D L V) R).
 - intros (_ & X & R). injection X as -> ->. eexists. split;[reflexivity|].
   apply (proj2 (direct_end _ _ _ pD D eq_refl)). split;[reflexivity|]. split;[reflexivity|].
   exact (proj2 (terminal_guard v P hb T D L V) R).
Qed.
End lin3e503_last.

Module lin3e503_train.
Import lin3b1_jump lin3s7_blk lin3e9_unit Znumtheory lin3e17_abs lin3e17_val lin3e0_fastphi lin3e503_abs lin3e503_last.
Local Open Scope N_scope.
Fixpoint train_number p q hb T :=
 match p with
 | O => False
 | S m => match m with
          | O => last_number q hb T
          | S _ => (normal q T \/ alternate q T) /\
                    train_number m (S q) hb (4*T-2*4^Z.of_nat (S m))%Z
          end
 end.
Lemma next_balance m T : (1<=m)%nat ->
 (4*T-8-Z.of_N (6*LpN m-4-2)=4*T-2*4^Z.of_nat (S m))%Z /\ 6<=6*LpN m-4.
Proof.
 intro M. pose proof (pow4_Lp m) as A.
 assert (L:5<=LpN m) by (destruct m;[lia|rewrite LpN_S;pose proof (LpN_pos m);lia]).
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_pow,nat_N_Z in A.
 change (Z.of_N 4) with 4%Z in A. lia.
Qed.
Lemma train_iff p : (1<=p)%nat -> forall q hb E w G, (2<=q)%nat ->
 ((exists v,absF q E w G (dtsN p)=Some (v,2) /\ finished hb v) <->
  6<=G /\ train_number p q hb (E-Z.of_N (G-2))%Z).
Proof.
 induction p as [|m IH];[lia|].
 intros _ q hb E w G H.
 change (dtsN (S m)) with (6*LpF m::dtsN m). rewrite LpF_eq.
 cbn [absF]. pose proof (LpN_pos m) as L.
 assert (D:6<=G \/ ~6<=G) by lia. destruct D as [A|A].
 2:{ rewrite (proj2 (N.leb_gt 6 G) ltac:(lia)). split;[intros (v & F & _);discriminate|tauto]. }
 rewrite (proj2 (N.leb_le _ _) A),(proj2 (N.leb_le 4 (6*LpN m)) ltac:(lia)).
 rewrite andb_true_l. set (T:=(E-Z.of_N (G-2))%Z).
 destruct m as [|m].
 - change (6*LpN 0-4) with 2. change (train_number 1 q hb T) with (last_number q hb T).
   rewrite <-(last_exact q hb T H). destruct (landF q T) as [u|].
   + cbn [dtsN absF]. split.
     * intros (v & F & B). injection F as <-. split;[exact A|exists u;auto].
     * intros (_ & v & F & B). injection F as <-. exists u;auto.
   + split;[intros (v & F & _)|intros (_ & v & F & _)];discriminate.
 - specialize (IH ltac:(lia) (S q) hb (4*T-8)%Z).
   change (train_number (S (S m)) q hb T) with
    ((normal q T \/ alternate q T) /\ train_number (S m) (S q) hb (4*T-2*4^Z.of_nat (S (S m)))%Z).
   rewrite <-(absorb_exact q T H).
   destruct (landF q T) as [u|].
   + specialize (IH u (6*LpN (S m)-4) ltac:(lia)).
     destruct (next_balance (S m) T ltac:(lia)) as (B & C).
     rewrite B in IH. rewrite IH. assert (U:exists w,Some u=Some w) by (exists u;reflexivity). tauto.
   + split;[intros (v & F & _)|intros (_ & (v & F) & _)];discriminate.
Qed.
End lin3e503_train.

Module lin3e503_merge.
Import lin3b1_jump lin3e9_unit Znumtheory lin3e15_cross lin3e17_abs lin3e15_psi lin3e17_val lin3e17_valb lin3e0_fastphi lin3e503_train lin3e28_merge
 lin3e503_mass lin3e27_merge.
Local Open Scope N_scope.
Definition full_merge p s G :=
 let q:=S p in let L:=LpN q in let hb:=L <? s in
 let rho:=if hb then s-L-1 else s-1 in
 1<=rho<L /\ 6<=G /\ train_number p q hb
   (Z.of_N (bOf q s)+Cw q hb-Z.of_N (G-2))%Z.
Theorem merge_exact p s n G :
 (4<=p)%nat ->
 ((exists pe rho m,mergeB (S p) s n G (dtsN p)=Some (pe,rho,m)) <-> full_merge p s G).
Proof.
 intro P. unfold full_merge,mergeB. cbv zeta. rewrite LpF_eq,blkFast_eq.
 set (q:=S p). set (L:=LpN q). set (hb:=L <? s).
 set (r:=if hb then s-L-1 else s-1). set (w:=blkN q r).
 assert (B:(2<=q)%nat) by (unfold q;lia).
 destruct ((2<=?q)%nat && (1<=?r) && (r<?L))%bool eqn:C.
 2:{ split;[intros (a & b & c & H);discriminate|intros ([I J] & _)].
     rewrite (proj2 (Nat.leb_le _ _) B),(proj2 (N.leb_le _ _) I),(proj2 (N.ltb_lt _ _) J) in C.
     discriminate. }
 rewrite !andb_true_iff,N.leb_le,N.ltb_lt in C. destruct C as ((_ & I) & J).
 assert (V:Ev w=(Z.of_N (bOf q s)+Cw q hb)%Z).
 { pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 I J ltac:(lia)) as A.
   fold L hb r w in A. rewrite A. ring. }
 rewrite <-V, <-(train_iff p ltac:(lia) q hb (Ev w) w G B).
 split.
 - intros (a & b & c & E). split;[lia|].
   destruct (absF _ _ _ _ _) as [[v g]|] eqn:A;[|discriminate].
   destruct (splitB _) as [u|] eqn:D;[|discriminate].
   destruct (okGS _) as [[l t]|] eqn:F;[|discriminate].
   destruct (_ && _)%bool eqn:U;[|discriminate].
   apply andb_true_iff in U as [U _]. apply N.eqb_eq in U. subst g.
   exists v. split;[reflexivity|]. exists u. rewrite F. auto.
 - intros (_ & v & A & u & D & F).
   rewrite A,D. destruct (okGS _) as [[l t]|];[|discriminate].
   rewrite (proj2 (N.leb_le _ _) (enough_cells p w (Ev w) n G v 2 P A)).
   do 3 eexists. reflexivity.
Qed.
End lin3e503_merge.

Module lin3e503_base.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e12_unit2 Znumtheory lin3e12_inv2 lin3e15_cross lin3e503_price.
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
Lemma follows y b k u v : more (okGS u) (okGS v) ->
 more (okGS (above_base y b k ++ u)) (okGS (above_base y b k ++ v)).
Proof. intro H. induction k;[exact H|apply more_part;exact IHk]. Qed.
Lemma one_test y k :
 let u:=above_base y 3 k in
 (isSome2 (okS (wIn u)) (okS (wOut u))=true <-> solvent y 3 39 k).
Proof.
 intro u. unfold wIn,wOut,u.
 rewrite !ordinary by reflexivity.
 pose proof (follows y 3 k [pB;pD;pDp] [pC;pB;pB;pDp] ltac:(vm_compute;split;discriminate)) as M.
 rewrite <-(enough_iff y 3 39 k [pB;pD;pDp] eq_refl).
 destruct (okGS (above_base y 3 k++[pB;pD;pDp])) as [[l s]|],
   (okGS (above_base y 3 k++[pC;pB;pB;pDp])) as [[r t]|];try reflexivity;contradiction.
Qed.
Lemma base_three y :
 y mod 4=0 -> (lowW y 3=[pB;pD;pD] <-> y mod 256=128).
Proof.
 intro F. split.
 - intro H. pose proof (Tv_lowW y 3) as T. rewrite H,F,N.add_0_r in T. exact (eq_sym T).
 - intro H. rewrite lowW_mod. change (4^N.of_nat 4) with 256. rewrite H. reflexivity.
Qed.
Lemma three_tail y k u :
 tail3 (lowW y (3+k))=Some u ->
 lowW y 3=[pB;pD;pD] /\ u=above_base y 3 k.
Proof.
 intro H. apply tail3_ok in H. unfold wNF in H. rewrite base_split in H.
 apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H.
 destruct (lowW y 3) as [|a [|b [|c [|d t]]]] eqn:E;
   pose proof (lowW_length y 3) as L;rewrite E in L;cbn [length] in L;try discriminate.
 cbn [rev app] in H. injection H as A B C D. subst. split;[reflexivity|].
 apply (f_equal (@rev ps)) in D. rewrite !rev_involutive in D. symmetry. exact D.
Qed.
End lin3e503_base.

Module lin3e537_digit.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e9_inv Znumtheory lin3e15_cross lin3e503_price lin3e503_base lin3e15_psi lin3e28_merge.
Local Open Scope N_scope.
Definition single_land P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 16=8 /\ solvent y 1 0 (P-1).
Lemma one_price y k :
 okG (above_base y 1 k++[pB]) <-> solvent y 1 0 k.
Proof.
 pose proof (enough_iff y 1 0 k [pB] eq_refl) as E.
 change (Z.of_N 0) with 0%Z in E. rewrite <-E.
 split.
 - intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C). rewrite C. reflexivity.
 - destruct (okGS _) as [[l s]|] eqn:C;[intro;exact (proj1 (okGS_ok _ _ _ C))|discriminate].
Qed.
Lemma one_out y k : okG (above_base y 1 k++[pB]) ->
 okG (above_base y 1 k++[pB;pB]).
Proof.
 intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C).
 pose proof (follows y 1 k [pB] [pB;pB] ltac:(vm_compute;split;discriminate)) as M.
 rewrite C in M. destruct (okGS (above_base y 1 k++[pB;pB])) as [[a b]|] eqn:D.
 - exact (proj1 (okGS_ok _ _ _ D)).
 - contradiction.
Qed.
Lemma one_split y P : (1<=P)%nat -> y mod 16=8 ->
 lowW y P=above_base y 1 (P-1)++[pB].
Proof.
 intros H R. replace P with (1+(P-1))%nat at 1 by lia.
 rewrite base_split,(lin3r20_jumpc.lowW_mod y 1).
 change (4^N.of_nat 2) with 16. rewrite R. reflexivity.
Qed.
Lemma one_join y P u : (1<=P)%nat -> y mod 4=0 ->
 lowW y P=u++[pB] -> y mod 16=8 /\ u=above_base y 1 (P-1).
Proof.
 intros H M E.
 assert (R:y mod 16=8).
 { pose proof (Tv_lowW y 1) as T.
   change (4^N.of_nat 2) with 16 in T.
   replace P with (P-1+1)%nat in E by lia. rewrite lowW_app in E.
   assert (A:lowW y 1=[pB]).
   { pose proof (f_equal (@length ps) E) as L.
     rewrite !length_app,!lowW_length in L. change (length [pB]) with 1%nat in L.
     assert (D:length u=(P-1)%nat) by lia.
     apply (f_equal (skipn (P-1))) in E.
     rewrite !skipn_app,lowW_length,D,Nat.sub_diag,!skipn_all2 in E
       by (rewrite ?lowW_length;lia).
     rewrite (skipn_all2 (n:=(P-1)%nat) u ltac:(lia)) in E. exact E. }
   rewrite A,M in T. change (Tv [pB]) with 8 in T. lia. }
 split;[exact R|]. rewrite (one_split _ _ H R) in E. symmetry. exact (app_inv_tail _ _ _ E).
Qed.
End lin3e537_digit.
