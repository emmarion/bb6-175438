(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e213_to_e220_choice e22_aend_to_aend e272_to_e501_sheet e27_to_e28_merge e481_to_e597_fixed e482_to_e492_test e488_link_to_link
 e492_to_e500_up e83_to_e89_tokj.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e501_affine.
Import lin3e83_law lin3e481_width lin3e488_res lin3e492_cycle lin3e501_family lin3e501_sheet lin3e214_end lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition factorV i j :=
 1021*1025*1479*1021^Z.of_nat (j-2)*p2 (4*Z.of_nat i-6-8*Z.of_nat (j-2)).
Definition slopeY k i j := (1600+30*factorV i j)*p4 k.
Definition tailY i j := 275+87*factorV i j.
Lemma expandY n k i j :
 1600*p4 (n+k)+275+1021*1025*Yq (n+k) i j=
 slopeY k i j*p4 n+tailY i j.
Proof.
 unfold slopeY,tailY,factorV,Yq,cqK,uK. rewrite <-p4_eq,p4plus. ring.
Qed.
Definition matchesV k i j h y z :=
 15*(Z.of_N (baseV y)+1)=slopeY k i j+tailY i j+p4 (S h)*z /\
 5*Z.of_N (slopeV y)=slopeY k i j+p4 (S h)*z.
Lemma moveY r a b c t m Y z :
 15*(a+1)=c+t+m*z -> 5*b=c+m*z ->
 3*Y=3*a+b*(r-1) -> 15*(Y+1)=c*r+t+(r*m)*z.
Proof.
 intros H F E. replace (15*(Y+1)) with (15*(a+1)+5*b*(r-1)) by lia.
 rewrite H,F. ring.
Qed.
Lemma family_value n y :
 3*Z.of_N (Tv (grow y n))=3*Z.of_N (baseV y)+Z.of_N (slopeV y)*(p4 n-1).
Proof.
 pose proof (f_equal Z.of_N (grow_value y n)) as G. unfold radix in G.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,N2Z.inj_sub in G by apply lin3e19_can.p4_pos.
 rewrite radix_Z in G. exact G.
Qed.
Theorem family_res n k i j h y z :
 matchesV k i j h y z -> (valueV y n<radix (S (n+h)))%N ->
 cycle_res (n+k) i j (S (n+h))=Z.of_N (valueV y n).
Proof.
 intros [A B] C.
 pose proof (moveY _ _ _ _ _ _ _ _ A B (family_value n y)) as D.
 replace (p4 n*p4 (S h)) with (p4 (S (n+h))) in D
  by (replace (S (n+h)) with (n+S h)%nat by lia;apply p4plus).
 unfold cycle_res. rewrite expandY. rewrite <-(residue15 _ _ _ _ D).
 replace (Z.of_N (Tv (grow y n))+1) with (Z.of_N (valueV y n)) by (unfold valueV;lia).
 apply Z.mod_small. rewrite <-radix_Z. unfold radix in C. lia.
Qed.
End lin3e501_affine.

Module lin3e501_window.
Import Individual62 lin3s7_blk lin3e22_climb lin3e28_cert lin3e482_checkwin lin3e501_family lin3e501_sheet.
Local Open Scope N_scope.
Definition pattern k h y a b l :=
 (1<=k<=h)%nat /\ (3<=h)%nat /\ linesV h y a b l /\
 sizeV y=h /\ normalV y /\ turnsV y /\ reserveV k h (turned y) /\
 readV k h a /\ readV k h b /\ readV k h l.
Lemma residuesV k h y a b l n :
 pattern k h y a b l ->
 let M:=radix (S (n+h)) in let v:=valueV y n in
 (M-(2*v+2) mod M) mod M=Tv (grow a n) /\
 (4*Tv (grow a n)+8) mod M=Tv (grow b n) /\
 (v+3) mod M=Tv (grow l n) /\ v-1=Tv (grow y n).
Proof.
 intros (_ & _ & H & _ & _ & _ & _ & _ & B & L) M v.
 destruct (lines_ok _ _ _ _ _ n H) as (E & _ & W & G & J).
 pose proof (proj2 (proj2 (read_word _ _ _ n B))) as R.
 pose proof (proj2 (proj2 (read_word _ _ _ n L))) as T.
 fold M v in E,W,G,J,R,T.
 assert (S0:1<=radix (n+k)) by apply lin3e19_can.p4_pos.
 rewrite (N.mod_small _ _ E). rewrite N.mod_small by lia. split;[lia|].
 split;[symmetry;apply (N.mod_unique _ _ 3);lia|].
 rewrite (N.mod_small (v+3) M) by lia. split;[lia|]. unfold v,valueV. lia.
Qed.
Lemma byte189 x : x mod 256=189 -> (x mod 4 =? 3)=false.
Proof.
 intro E. apply N.eqb_neq. pose proof (N.div_mod x 256 ltac:(lia)).
 pose proof (N.div_mod x 4 ltac:(lia)). lia.
Qed.
Lemma withinV q a k m : 8*q+7<=k -> 2*a+k+7<=2*m -> a+4*q+7<=m.
Proof. intros;lia. Qed.
Lemma withinB q a b k m : 8*q+7<=k -> 2*a+k+7<=2*m ->
 4*a+8=b+3*m -> b+8*q+7<=m.
Proof. intros;lia. Qed.
Local Opaque Tv grow valueV.
Theorem window_family k h y a b l n q :
 pattern k h y a b l ->
 N.of_nat (2*(n+k)+(n+h)+2)<=q -> 8*q+7<=radix (n+k) ->
 wquick q (n+k) (n+h) 0 (valueV y n)=true.
Proof.
 intros P Q D. destruct (residuesV _ _ _ _ _ _ n P) as (A & B & L & Y).
 destruct P as (K & H & T & Len & F & R & U & Ha & Hb & Hl).
 destruct (lines_ok _ _ _ _ _ n T) as (_ & E & _ & G4 & _).
 pose proof (byte189 _ E) as J.
 destruct (read_word _ _ _ n Ha) as (A0 & A1 & A2).
 destruct (read_word _ _ _ n Hb) as (B0 & B1 & B2).
 destruct (read_word _ _ _ n Hl) as (L0 & L1 & L2).
 assert (Y0:lowW (Tv (grow y n)) (n+h)=grow y n).
 { assert (length (grow y n)=(n+h)%nat) by (rewrite grow_len,Len;reflexivity).
   rewrite <-H0. apply lowW_Tv. exact (grow_nf _ _ F). }
 assert (G:w3B (4*q) (grow y n)=true).
 { refine (grow_turn y n (4*q) R (proj1 (proj2 U)) _).
   destruct (reserve_word _ _ _ n U) as (X & _ & Z0). rewrite X. clear - Z0 D. lia. }
 clear T. unfold radix in *. unfold wquick. cbv zeta.
 rewrite A,B,J,E,L,Y,A0,B0,L0,Y0,A1,B1,L1,G.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 pose proof (withinV _ _ _ _ D A2) as Ea.
 pose proof (withinB _ _ _ _ _ D A2 G4) as Eb.
 pose proof (withinV _ _ _ _ D L2) as El.
 clear - K H D Q Ea Eb El.
 repeat split;try reflexivity;try assumption;clear - K H;lia.
Qed.
End lin3e501_window.

Module lin3e501_link.
Import lin3e35_kap lin3e481_width lin3e488_link lin3e492_cycle lin3e492_quick lin3e501_family lin3e501_sheet lin3s7_blk lin3e501_window
 lin3e501_affine lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sectionV h cut x : ends :=
 let w:= lowW x h in (firstn cut w,skipn cut w).
Definition child_family k i j d :=
 let h:=k+d in let M:=radix (S h) in
 let Y:=Z.to_N (cycle_res k i j (S h)) in
 let A:=((M-(2*Y+2) mod M) mod M)%N in
 let B:=((4*A+8) mod M)%N in
 let y:=sectionV h (d-1) (Y-1)%N in
 let a:=sectionV h (d-1) A in
 let b:=sectionV h (d-2) B in
 let l:=sectionV h (d-1) ((Y+3) mod M)%N in
 let z:=((5*Z.of_N (slopeV y)-slopeY k i j)/p4 (S h))%Z in
 pattern (k+4) h y a b l /\ matchesV k i j h y z.
Lemma lessV v m : (2*v+2<m)%N -> (v<m)%N.
Proof. lia. Qed.
Theorem child_family_sound k i j d ka :
 6<=k<=ka -> 2*S (ka+d)<=P0K ka -> child_family k i j d ->
 next_test_at ka i j d=true.
Proof.
 intros [K L] H F. unfold child_family in F.
 set (h:=k+d) in F. set (M:=radix (S h)) in F.
 set (Y:=Z.to_N (cycle_res k i j (S h))) in F.
 set (A:=((M-(2*Y+2) mod M) mod M)%N) in F.
 set (B:=((4*A+8) mod M)%N) in F.
 set (y:=sectionV h (d-1) (Y-1)%N) in F.
 set (a:=sectionV h (d-1) A) in F.
 set (b:=sectionV h (d-2) B) in F.
 set (l:=sectionV h (d-1) ((Y+3) mod M)%N) in F.
 destruct F as (P & E).
 set (n:=ka-k). assert (D:ka=n+k) by (clear - L n;unfold n;lia).
 pose proof P as (_ & _ & Q & _).
 pose proof (proj1 (lines_ok _ _ _ _ _ n Q)) as U.
 pose proof (family_res n _ _ _ _ _ _ E (lessV _ _ U)) as V.
 unfold next_test_at. rewrite <-compact_size by (clear - K L;lia).
 replace (ka+d) with (n+h) by (clear - D h;unfold h;lia).
 replace (ka+4) with (n+(k+4)) by (clear - D;lia).
 rewrite D at 2. rewrite V,N2Z.id.
 apply (window_family _ _ _ _ _ _ n _ P).
 - clear - H D h K. unfold child_size,PK,h. lia.
 - apply (proj2 (min_width ka (n+(k+4)) ltac:(clear - K L;lia))). clear - D. lia.
Qed.
End lin3e501_link.

Module lin3e501_test.
Import lin3e501_link lin3e492_quick.
Local Open Scope nat_scope.
Lemma family28 : child_family 77 28 7 7.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma family12 : child_family 38 12 3 6.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma family20 : child_family 56 20 5 9.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma before28 :
 forallb (fun k=>next_test_at k 28 7 7) (seq 6 71)=true.
Proof. match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) end. Qed.
End lin3e501_test.
