From BusyCoq Require BB62 TM.
From L3 Require lin3e671_law lin3e705_end lin3e83_law lin3ex7_c_w14_facts lin3ex7_c_x47_step lin3ex7_c_x48_step lin3ex7_pow lin3f27_link lin3i22_rear lin3v05_end lin3w02_s16gen lin3x32_frame lin3x48_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3e137_cnt.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_level lin3ex7_c_y03_gap lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Definition fullKind (r:RegLevel) : bool := match gS r,gR r,gW r with FourLean,Extra,Paid => true | _,_,_ => false end.
Definition fullT (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 3 &&& fullKind r &&& commonT n0 z r.
Theorem full_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> fullT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold fullT in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (M & B). apply Nat.eqb_eq in M.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 unfold fullKind in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);try discriminate B. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ex7_c_x47_step.fold_four_full_step n0 z src _ _ _ _ _ _ Kz M Z1 (cap_ok z Zb) (proj1 SP) (proj2 SP) P (proj1 RP) (proj2 RP) Big EX EF Rw Fl Start Nx).
Qed.
Definition halfZ (m:nat) : Z := ((46*((4^Z.of_nat (m+2)-1)/3)+7-Z.of_nat m)/2)%Z.
Definition evenT (m:nat) (Q:Z) : bool := let v:=halfZ m in let h:=(20+4*Q)%Z in
 Nat.odd m &&& (3*(2*v+Z.of_nat m+5-12)=?46*(4^Z.of_nat (m+2)-1))%Z &&& (0<=?Q)%Z &&& (2*h+2<=?v+1)%Z &&& Z.even (((v+1)-2*h-(if Z.even (v+1) then 2 else 1))/2)%Z.
Lemma even_nat_z (a:nat) : Nat.even a=Z.even (Z.of_nat a).
Proof.
 destruct (Nat.even a) eqn:E;symmetry.
 - apply Nat.even_spec in E. destruct E as (b & ->). apply Z.even_spec. exists (Z.of_nat b). lia.
 - assert (O:Nat.odd a=true) by (unfold Nat.odd;rewrite E;reflexivity). apply Nat.odd_spec in O. destruct O as (b & ->).
   rewrite <-Z.negb_odd. replace (Z.odd (Z.of_nat (2*b+1))) with true;[reflexivity|]. symmetry. apply Z.odd_spec. exists (Z.of_nat b). lia.
Qed.
Lemma even_ok m q Q : Z.of_nat q=Q -> evenT m Q=true -> Nat.even (lin3e705_end.turnsLeft m (20+4*q))=true.
Proof.
 intros EQ H. unfold evenT in H. cbv zeta in H. do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Z.eqb_eq in A2. apply Z.leb_le in A0,A1.
 assert (Ev:Nat.even m=false) by (unfold Nat.odd in H;destruct (Nat.even m);[discriminate|reflexivity]).
 assert (Vk:Z.of_nat (kL m)=halfZ m) by (apply (kL_num m (4^Z.of_nat (m+2)) 5 (halfZ m) eq_refl);[rewrite Ev;reflexivity|exact A2]).
 assert (Vc:Z.of_nat (cntA m false)=(halfZ m+1)%Z) by (unfold cntA;rewrite Ev;cbv iota;rewrite Nat2Z.inj_succ,Vk;reflexivity).
 rewrite even_nat_z. unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount. rewrite even_nat_z,Vc. rewrite Nat2Z.inj_div.
 revert A Vc A0 A1. generalize (halfZ m) (cntA m false). intros v c A Vc A0 A1.
 replace (Z.of_nat (c-2*(20+4*q)-(if Z.even (v+1) then 2 else 1))) with (v+1-2*(20+4*Q)-(if Z.even (v+1) then 2 else 1))%Z by (destruct (Z.even (v+1));lia).
 exact A.
Qed.
Definition switchT (n0 z:nat) (r:RegLevel) : bool := (Z.of_nat z<=?1000000)%Z &&& let k:=level (S n0) in let X:=scaleT k in let F:=callZ r in
 modT k 0 &&& (gC r mod 4=?3)%Z &&& sizeT k z r &&& (1<=?gQ r)%Z &&& leT k (gQ r) (2401*1021) 472 &&& gtT k (gQ r) (2399*1021) 421 &&& evenT (S (S n0)) (gQ r) &&&
 rootT k First (gC r) &&& frontT (row 2 r) (above z r) z &&& paidF k X F (row 0 r) &&& restF k z X (row 0 r) (row 1 r) (row 2 r) (above z r) &&& lin3ex7_c_w14_facts.childT k (row 2 r) (above z r) z.
Lemma switch_ok k Q : 7<=k -> (1<=Q)%Z -> leT k Q (2401*1021) 472=true -> gtT k Q (2399*1021) 421=true -> Z.of_nat (lastTurn k)=Q /\ lin3x48_switch.switchTwo k (lastTurn k).
Proof.
 intros K Q1 A B. assert (X:(0<=lin3e83_law.pK k)%Z) by (rewrite scale_ok;exact (scale_nn k)).
 apply (le_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (gt_ok k Q K Q1) in B;[|discriminate|discriminate|exact X].
 assert (W:lin3x48_switch.switchTwo k (Z.to_nat Q)) by (unfold lin3x48_switch.switchTwo;cbv zeta;clear - A B;lia).
 assert (E:lastTurn k=Z.to_nat Q).
 { pose proof (lin3x48_switch.switch_two_stop _ _ W) as S. rewrite (q_succ Q Q1) in S|-*. apply (lin3w02_s16gen.stop_turn k _ K);rewrite S;discriminate. }
 rewrite E. split;[exact (q_val Q Q1)|exact W].
Qed.
Theorem switch_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> switchT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H. unfold switchT in H. apply both in H. destruct H as (Zc & H). apply Z.leb_le in Zc. cbv zeta in H.
 apply both in H. destruct H as (H & Ct). apply both in H. destruct H as (H & Rs). apply both in H. destruct H as (H & Pd). apply both in H. destruct H as (H & Fr).
 apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & Ev). apply both in H. destruct H as (H & B2). apply both in H. destruct H as (H & B1).
 apply both in H. destruct H as (H & Q1). apply both in H. destruct H as (H & Sz). apply both in H. destruct H as (M & M3). apply Nat.eqb_eq in M. apply Z.leb_le in Q1.
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3. clear A4.
 assert (K:7<=level (S n0)) by (clear - Sz;lia).
 destruct (switch_ok _ _ K Q1 B1 B2) as (VQ & Sw). destruct (root_ok _ First (gC r) K Ro) as (V & _).
 rewrite paid_eq in Pd. rewrite rest_eq in Rs.
 destruct (lin3ex7_c_x48_step.child_level_step_switch3 n0 z src _ _ _ _ _ _ Sz M A5 Zc Sw (even_ok _ _ _ VQ Ev) (first_toll _ (gC r) K Ro)
   ltac:(clear - A3 V;lia) ltac:(clear - A2 V VQ;lia) (mod_date _ r 3 V M3) (scale_ok _) (final_ok _ (gC r) ltac:(clear - A3;lia) V) Pd Rs Ct (front_ok _ _ _ Fr) Start Nx) as (dst & Run & Out & Hand).
 exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
End WidthS.
